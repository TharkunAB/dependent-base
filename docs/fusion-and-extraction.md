# Efficient Code Extraction, List Fusion, and Linear Array Notes

This note records `-O2 -ddump-simpl -ddump-rule-firings` measurements for
dependently typed list fusion, zero-bit proof extraction in trees, and
linear mutable arrays across `dependent-base`, `dependent-containers`, and
`dependent-array`.

## 1. Fusion-preserving dependently typed list operations

### Existing `dependent-base` list operations

`Data.List.Dependent` re-exports `GHC.Internal.Base.map` and `(++)` directly.
Compiling a client pipeline at `-O2` (with rewrite rules enabled):

```haskell
sumDepMap :: [Int] -> Int
sumDepMap xs = foldr (+) 0 (DL.map (+ 1) (DL.map (* 2) xs))
```

fires the full `base` shortcut-fusion chain (`map`, `fold/build`, `mapFB`,
`fold/build`) and compiles to the exact same unboxed `Int#` worker loop as
ordinary `Prelude.map` (GHC CSEs `sumDepMap = sumPreludeMap`):

```text
Rec {
$wgo = \ ds ->
  case ds of {
    [] -> 0#;
    : y ys ->
      case y of { I# x ->
      case $wgo ys of ww { __DEFAULT -> +# 1# (+# ww (*# x 2#)) }
      }
  }
end Rec }
```

No intermediate list cells are allocated.

### Custom certified fusible list operations

Writing a custom recursive `mapFused` with `-fwrite-source-equations` and
shortcut-fusion `{-# RULES #-}` reveals two compiler constraints:

1. **Do not place `{-# RULES #-}` in the `-fwrite-source-equations` module.**
   When `"mapFused/build"` and `"mapFusedList"` live in the same module as
   `mapFused` and `foldrFused`, the rules fire during simplification of that
   module, tying `mapFused` and `foldrFused` into a mutual `Rec` group and
   dropping `mapFused`'s certified equations.
2. **Proof modules must keep `-fno-enable-rewrite-rules`.**
   When a function has an active rewrite rule, GHC rejects reducing that
   function in a type inside a module with `-fenable-rewrite-rules` enabled
   (`GHC-83605: A rewrite rule can change the result of ..., which GHC uses to
   check a dependent type`).

Separating the three roles into three modules resolves both constraints today:

1. **`Defs` (`-fwrite-source-equations`, no rules)**: defines `mapFused`
   (`{-# INLINE [0] mapFused #-}`) and `foldrFused` (`{-# INLINE [0] foldrFused #-}`),
   producing certified equations in the interface.
2. **`Proofs` (`-fno-enable-rewrite-rules`)**: imports `mapFused (..)` from
   `Defs` and proves laws such as `mapFusedId :: foreach (xs :: [a]) -> mapFused id xs :~: xs`.
3. **`Rules` + client code (`-O2`, rules enabled)**: `Rules` attaches the
   `build`/`foldr` `{-# RULES #-}` pragmas; client code imports `Rules` and
   `Proofs`.

Measured at `-O2 -dcore-lint -dstg-lint`, the client pipeline
`foldrFused (+) 0 (mapFused (+ 1) (mapFused (* 2) xs))` fires `mapFused/build`,
`foldrFused/build`, and `mapFusedFB`, and GHC CSEs `sumFusedMap`,
`sumDepMap`, and `sumPreludeMap` into the same single allocation-free unboxed
`Int#` loop.

### Compiler opportunities for fusion

- **Proof-carrying or sound rewrite rules**: attaching a propositional equality
  proof to a `{-# RULES #-}` pragma would let GHC keep certified equation
  reduction active alongside fusion rules without splitting proof and rule
  modules.
- **Preserving `FinalCoreSourceTable` under `NOINLINE [0]`/`NOINLINE [1]`**:
  phase-controlled `NOINLINE` pragmas are standard for fusion; ensuring
  certified tables survive `NOINLINE [k]` uniformly simplifies library code.

## 2. Zero-bit proofs and single-object layouts in verified trees

Placing existential height quantifiers and `(~)` equality constraints **after**
the retained key binder `foreach (k0 :: k) ->` lets GHC unbox both bound proofs
into `ZeroBitRep` `CoVar`s (zero heap words at runtime) and pack each internal
node into a single heap object.

Measured `-O2 -ddump-simpl` Core for `lookupBST` and `lookupAVL`:

```text
lookupBST = \ @k @lo @hi @v cmp q t ->
  case t of {
    Leaf -> Nothing;
    Node k0 co co1 v1 l r ->
      case cmp q k0 of {
        LT -> lookupBST cmp q l;
        EQ -> Just v1;
        GT -> lookupBST cmp q r
      }
  }

lookupAVL = \ @k @lo @hi @h @v cmp q t ->
  case t of {
    ALeaf co -> Nothing;
    ANode k0 @hl @hr co co1 _ v1 l r ->
      case cmp q k0 of {
        LT -> lookupAVL cmp q l;
        EQ -> Just v1;
        GT -> lookupAVL cmp q r
      }
  }
```

- `BST.Node` uses the exact 4 payload words `(k0, v, l, r)` of unindexed
  `PlainBST.PNode`, with zero proof words (`co`, `co1` are zero-bit coercions).
- `AVL.ANode` uses a single heap object of 5 payload words `(k0, bal, v, l, r)`,
  with zero proof words and no wrapper indirection.
- `RB.RNode` and `RB.BNode` (`Data.Tree.RedBlack.Dependent`) place
  `c ~ R` / `(c ~ B, bh ~ Succ bh')` alongside both bound equalities in the
  `(~) =>` context after `foreach (k0 :: k) ->`. GHC unboxes all 3–4 equality
  constraints directly into zero-bit `~#` coercions, giving each Red-Black node
  the exact 4 payload words `(k0, v, l, r)` of an unverified Red-Black tree
  while statically enforcing ordering, color, and uniform black-height.
- `Heap.HNode` (`Data.Heap.Dependent`) places `(r ~ Succ rr, isNotGT (cmpExt cmp lo (Key x)) ~ True, leNatBool rr rl ~ True)`
  in the `(~) =>` context after `foreach (x :: k) ->`. GHC unboxes all three
  constraints into zero-bit `~#` coercions, giving each Leftist Heap node the
  exact 4 payload words `(x, rank, l, r)` of an unverified Okasaki leftist heap
  while statically enforcing min-heap order and the leftist rank invariant.
- All `forall` index parameters (`@k`, `@lo`, `@hi`, `@h`, `@hl`, `@hr`, `@c`,
  `@cl`, `@cr`, `@bh`, `@bh'`, `@r`, `@rl`, `@rr`) erase completely.

### Remaining tree/sequence extraction work

1. **Spine strictness (`!`) on container constructors (verified at runtime)**:
   strict bangs (`!`) are active on both ordinary indexed constructors
   (`Data.Sequence.Dependent`: `SNat.SSucc`, `Node2`/`Node3`, `Digit`,
   `FingerTree.Single`/`Deep`) and retained-binder constructors (`BST.Node`,
   `AVL.ANode`, `RB.RNode`/`BNode`, `Heap.HNode`, `BoundedQueue`, `DTBQueue`).
   `dependent-containers-laws` verifies cross-module at both `-O0` and `-O2`
   that constructing `BST.Node`, `AVL.ANode`, `RB.RNode`, `RB.BNode`, or
   `Heap.HNode` with a bottom subtree or balance witness throws `ErrorCall`
   immediately.
2. **Peano `SNat` measures in `Data.Sequence.Dependent`**:
   `Data.Sequence.Dependent` caches subtree sizes as unary Peano `SNat` values
   so `sPlusAssoc` and `splitFin` work without axioms. Pairing machine
   `Int#`/`Word#` measures with an erased `Nat` index will yield O(1)
   machine-word measure arithmetic.

## 3. Linear interoperability (`dependent-linear`) and mutable arrays (`dependent-array`)

`dependent-linear` builds directly on `linear-base` (`Ur`, `Consumable`,
`Dupable`, `Movable`, and standard linear pairs `(a, b)`), adding
`dependent-base` bridge instances, length-indexed linear vectors (`LVec n a`),
and indexed linear state protocols (`LTrans`, `Budget n`, `LinearChannel`).

`dependent-array` combines `-XDependentTypes` (type-level length `n :: Nat`,
total bounds-checked indexing via `Fin n`, `LTNat i n`, and machine-word
`Ix n`) with `dependent-linear` / `linear-base` (linearly owned `MArray n a`
returning `(Ur a, MArray n a)` and zero-copy `freeze :: MArray n a %1 -> Ur (Array n a)`).

Measured `-O2 -ddump-simpl` Core for an in-place swap followed by `freeze`:

```haskell
swapInPlaceAndFreeze :: forall {n :: Nat} {a}. Ix n -> Ix n -> Array n a -> Array n a
swapInPlaceAndFreeze i j arr =
    MA.thaw arr (\m0 -> MA.freeze (MA.swapIx i j m0))
```

compiles to:

```text
$wswapInPlaceAndFreeze = \ @n @a i j ww ->
  runRW# (\ s0 ->
    case thawArray# ww 0# (sizeofArray# ww) s0 of { (# _, ipv1 #) ->
    case i of { UnsafeMkIx i# ->
    runRW# (\ s ->
      case readArray# ipv1 i# s of { (# _, ipv3 #) ->
      case j of { UnsafeMkIx i#1 ->
      runRW# (\ s1 ->
        case readArray# ipv1 i#1 s1 of { (# _, ipv5 #) ->
        runRW# (\ s2 ->
          case writeArray# ipv1 i# ipv5 s2 of { __DEFAULT ->
          runRW# (\ s3 ->
            case writeArray# ipv1 i#1 ipv3 s3 of { __DEFAULT ->
            runRW# (\ s4 ->
              case unsafeFreezeArray# ipv1 s4 of { (# _, ipv7 #) -> ipv7 })
            })
          })
        })
      }
      })
    }
    })
```

- Length index `@n` is completely erased.
- Zero runtime bounds checks on `readArray#` and `writeArray#`.
- Zero `(,)`, `Ur`, or `UnsafeMkMArray` heap allocations.
- Exact sequential primop ordering ending in zero-copy `unsafeFreezeArray#`.

### Unboxed `ByteArray#` linear arrays (`Data.Array.Int.Dependent`)

`Data.Array.Int.Dependent` pairs length-indexed immutable `IntArray n`
(`ByteArray#`) with linear mutable `MIntArray n` (`MutableByteArray# RealWorld`)
and zero-copy `freezeIntArray` (`unsafeFreezeByteArray#`).

Measured `-O2 -ddump-simpl` Core for an in-place swap followed by `freezeIntArray`:

```haskell
swapIntInPlaceAndFreeze :: forall {n :: Nat}. IA.Ix n -> IA.Ix n -> IA.IntArray n -> IA.IntArray n
swapIntInPlaceAndFreeze i j arr =
    IA.thawIntArray arr (\marr -> IA.freezeIntArray (IA.swapMIntArrayIx i j marr))
```

compiles to:

```text
$wswapIntInPlaceAndFreeze
  :: forall (n :: Nat). Ix n -> Ix n -> ByteArray# -> ByteArray#
$wswapIntInPlaceAndFreeze = \ @n i j ww ->
  runRW# (\ s0 ->
    let { bytes# = sizeofByteArray# ww } in
    case newByteArray# bytes# s0 of { (# ipv, ipv1 #) ->
    case copyByteArray# ww 0# ipv1 0# bytes# ipv of { __DEFAULT ->
    case i of { UnsafeMkIx i# ->
    runRW# (\ s ->
      case readIntArray# ipv1 i# s of { (# _, ipv3 #) ->
      case j of { UnsafeMkIx i#1 ->
      runRW# (\ s1 ->
        case readIntArray# ipv1 i#1 s1 of { (# _, ipv5 #) ->
        runRW# (\ s2 ->
          case writeIntArray# ipv1 i# ipv5 s2 of { __DEFAULT ->
          runRW# (\ s3 ->
            case writeIntArray# ipv1 i#1 ipv3 s3 of { __DEFAULT ->
            runRW# (\ s4 ->
              case unsafeFreezeByteArray# ipv1 s4 of { (# _, ba# #) -> ba# })
            })
          })
        })
      }
      })
    }
    }
    })
```

- Length index `@n` is completely erased.
- Zero runtime bounds checks on `readIntArray#` and `writeIntArray#`.
- Zero `Int` boxing (`ipv3` and `ipv5` remain unboxed `Int#` registers across
  reads and writes), zero `(,)`/`Ur`/`UnsafeMkMIntArray` allocations, and
  zero-copy `unsafeFreezeByteArray#`.
- `sumIntArray` constant-folds `sizeOf (0 :: Int)` to `8#` and compiles to a
  tight allocation-free `Int# -> Int# -> Int#` loop over `indexIntArray#`.
- `appendArray` and `appendIntArray` erase `@m` and `@n` and compile directly
  to `newArray#`/`newByteArray#`, two bulk `copyArray#`/`copyByteArray#`
  primops, and zero-copy `unsafeFreezeArray#`/`unsafeFreezeByteArray#`.
- `sliceArray` and `sliceIntArray` carry GHC demand signature
  `<1L><1L><A><1!P(L)>`: the `LE (plus off len) n` proof argument is marked
  absent (`<A>`) and dropped completely, while `sliceArray` compiles to a
  single `cloneArray#` primop and `sliceIntArray` multiplies by literal `8#`
  and compiles to `newByteArray#` + `copyByteArray#` + `unsafeFreezeByteArray#`
  with zero runtime bounds checks.

### Dimension-indexed unboxed matrices (`Data.Matrix.Dependent`)

`Data.Matrix.Dependent` stores an immutable `IntMatrix rows cols` as a flat
row-major `ByteArray#` alongside unboxed row and column counts (`Int#`), and
pairs it with a linearly owned mutable `MIntMatrix rows cols` supporting
in-place element updates and zero-copy `freezeIntMatrix`.

Measured `-O2 -ddump-simpl` Core for `mulIntMatrix :: IntMatrix m k -> IntMatrix k n -> IntMatrix m n`:

```text
$wmulIntMatrix = \ @m @k @n ww ww1 ww2 ww3 ww4 ->
  runRW# (\ s0 ->
    case newByteArray# (*# (*# ww ww3) 8#) s0 of { (# ipv, ipv1 #) ->
    letrec {
      dot = \ aRow# j# t# acc# ->
        case <# t# ww1 of {
          __DEFAULT -> acc#;
          1# -> dot aRow# j# (+# t# 1#)
                  (+# acc# (*# (indexIntArray# ww2 (+# aRow# t#))
                               (indexIntArray# ww4 (+# (*# t# ww3) j#))))
        }; } in
    letrec {
      goCol = \ dst# aRow# cRow# j# s ->
        case <# j# ww3 of {
          __DEFAULT -> s;
          1# -> case writeIntArray# dst# (+# cRow# j#) (dot aRow# j# 0# 0#) s of s'
                { __DEFAULT -> goCol dst# aRow# cRow# (+# j# 1#) s' }
        }; } in
    join {
      $j s2 = case unsafeFreezeByteArray# ipv1 s2 of { (# _, ba# #) ->
              (# ww, ww3, ba# #) } } in
    joinrec {
      goRow dst# i# s = case <# i# ww of {
        __DEFAULT -> jump $j s;
        1# -> case goCol dst# (*# i# ww1) (*# i# ww3) 0# s of s'
              { __DEFAULT -> jump goRow dst# (+# i# 1#) s' }
      }; } in
    jump goRow ipv1 0# ipv
    })
```

- All three Peano dimension indices (`@m`, `@k`, `@n`) erase completely.
- `mulIntMatrix` allocates a single flat `ByteArray#` of size `m * n * 8#`
  bytes, executes an unboxed `Int#` triple loop (`goRow`/`goCol`/`dot`) with
  zero runtime bounds checks and zero `Int` boxing, and returns the result via
  zero-copy `unsafeFreezeByteArray#`.

### Domain-indexed bitsets (`Data.BitSet.Dependent`) and circular ring buffers (`Data.RingBuffer.Dependent`)

`Data.BitSet.Dependent` packs `n` bits into `ceil(n / 64)` machine words inside
a flat `ByteArray#`, enforcing zero trailing bits above `n - 1` so word-wide
operations need no masking. Measured `-O2 -ddump-simpl` Core:

- `$wpopCountBitSet` erases `@n`, constant-folds `wordBits# ()` to literal
  `64#`, and calls `popCountWordsLoop#` — a tight unboxed `Int#` loop summing
  `word2Int# (popCnt# (indexWordArray# ba# w#))` with zero heap allocation.
- `unionBitSet`, `interBitSet`, `diffBitSet`, and `xorBitSet` run unboxed
  `Word#` loops (`or#`, `and#`, `xor#`, `not#`) directly over `indexWordArray#`
  and `writeWordArray#`, finishing with zero-copy `unsafeFreezeByteArray#`.
- `Data.RingBuffer.Dependent` enforces positive capacity (`LTNat Zero cap`) at
  allocation, keeps `(cap#, head#, len#)` as unboxed `Int#` fields alongside a
  single fixed-size `MutableArray#`, uses branch-only wraparound (`nextIdx#`,
  `prevIdx#`, `addMod#` — zero integer division), and clears vacated slots on
  every pop or `clearRing` to prevent space leaks.

### Linear union-find (`Data.DisjointSet.Dependent`) and zero-copy byte slices (`Data.ByteSlice.Dependent`)

- `Data.DisjointSet.Dependent` stores parent and rank tables as two flat
  unboxed `MutableByteArray#` buffers alongside unboxed `(n#, comps#)`. Path
  halving (`findRootLoop#`) and union-by-rank (`unionIx`) execute directly on
  `readIntArray#`/`writeIntArray#` with zero bounds checks and zero `Int`
  boxing.
- `Data.ByteSlice.Dependent` stores `(off#, len#, ByteArray#)` directly:
  - `sliceBytes`, `takeBytes`, `dropBytes`, and `splitAtBytes` drop the `LE`
    proof argument and construct a zero-copy view in O(1) by adding `off#`.
  - `eqBytes` and `compareBytes` compile directly to GHC's native
    `compareByteArrays#` (`memcmp`) primop with zero allocation.
  - `hashBytesLoop#` compiles to a tight unboxed `Word#` register loop over
    `word8ToWord# (indexWord8Array# ba# (+# off# i#))` computing 64-bit FNV-1a.

## 4. Effect stacks (`dependent-transformers`, `dependent-mtl`) and STM invariants (`dependent-stm`)

### Accumulating `WriterT` and FunExt-free capability lifting

- `Control.Monad.Trans.Writer.Dependent` represents `WriterT w m a` as an
  accumulator-passing function `w -> m (a, w)` starting from `wMempty` in
  `runWriterT`. This avoids quadratic left-nested log appends and lets
  `LawfulMonad` and `LawfulMonadTrans` compose with erased continuations
  without function extensionality.
- Erasing the value index in `mLeftId` and `liftReturn` and providing erased
  left congruence (`mBindCongL`) in `LawfulMonad` allow all four capability
  classes in `dependent-mtl` (`LawfulMonadReader`, `LawfulMonadState`,
  `LawfulMonadError`, `LawfulMonadWriter`) to lift their algebraic laws across
  arbitrary stack permutations of `IdentityT`, `ReaderT`, `StateT`, `ExceptT`,
  and `WriterT` without `foreach` runtime witnesses on intermediate
  computations.

### Zero-bit size equalities in `dependent-stm`

- `Control.Concurrent.STM.Invariant.Dependent` builds `InvTVar a p` directly on
  `GHC.Conc.Sync.TVar (Sigma a p)` with zero external transitive dependencies.
  Every transactional read exposes the invariant witness `p x`, and every write
  or blocking `waitUpdateInvTVar` transition statically requires a proof for
  the replacement state.
- `Control.Concurrent.STM.TBQueue.Dependent` stores a two-list FIFO queue
  `BoundedQueue cap a` with cached size `sz`, zero-bit equality coercion
  `sz ~ plus backLen frontLen`, and bound witness `LE sz cap`. Putting
  `backLen` on the left of `plus` makes `tryEnqueueBounded` strictly O(1) with
  zero arithmetic proof traversal, while `DTBQueue` enforces positive capacity
  `LTNat Zero cap` at allocation time and zero-bit `cap ~ cap0` inside
  `MkDTBQueue`.
