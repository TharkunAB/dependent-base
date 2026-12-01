# Efficient Code Extraction and List Fusion Notes

This note records `-O2 -ddump-simpl -ddump-rule-firings` measurements for
dependently typed list fusion and erased-proof runtime extraction across
`dependent-base` and `dependent-containers`.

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

## 2. Erased proofs and runtime extraction

Inspecting `-O2 -ddump-simpl` Core for `lookupPlain`, `lookupBST`,
`lookupAVL`, and `sumViaErasedProof` shows what is already zero-overhead and
where representation overhead remains:

### Zero-overhead today

- All `forall` type and index parameters (`@k`, `@lo`, `@hi`, `@h`, `@n`) erase
  completely.
- `Data.Tree.BST.Dependent.lookupBST` compiles to the same core loop as the
  unindexed `PlainBST.lookupPlain`, performing zero proof inspection during
  lookup:

  ```text
  lookupBST = \ @k @lo @hi @v cmp q t ->
    case t of {
      Leaf -> Nothing;
      Node k0 v1 _ _ l r ->
        case cmp q k0 of {
          LT -> lookupBST cmp q l;
          EQ -> Just v1;
          GT -> lookupBST cmp q r
        }
    }
  ```

- `Data.Tree.AVL.Dependent.lookupAVL` likewise performs zero proof inspection
  during lookup.

### Remaining runtime overheads to address

1. **Boxed `(:~:)` proof fields in data constructors and functions**:
   - In `BST.Node` and `AVL.MkAVLBranch`, each stored `cmpExt cmp lo (Key k0) :~: LT`
     is a lifted boxed field (two extra pointer words per tree node).
   - In `sumViaErasedProof :: forall (xs :: [Int]). (xs :~: xs) -> [Int] -> Int`,
     matching `Refl` forces the lifted box at runtime (`case ds of { Refl ww -> ... }`).
   - Supporting unlifted/erased equality constraints or zero-bit proof fields
     inside retained constructors would match unindexed node layouts word-for-word.
2. **Two-object AVL node layout (`ANode bal (MkAVLBranch ...)`):**
   - Retained constructors currently disallow existential binders, GADT result
     equalities, and `StrictData`/`UNPACK` (`GHC-83605`).
   - `Data.Tree.AVL.Dependent` therefore splits each internal node into `ANode`
     (existential heights + `Balance`) and `MkAVLBranch` (`foreach (k0 :: k)`),
     adding one pointer indirection per node in `lookupAVL`.
   - Supporting existential binders or `UNPACK` on retained constructors would
     flatten `AVL` nodes into one heap object.
3. **Peano `SNat` measures in `Data.Sequence.Dependent`**:
   - `Data.Sequence.Dependent` caches subtree sizes as unary Peano `SNat`
     values so `sPlusAssoc` and `splitFin` work without axioms.
   - Replacing runtime unary `SNat` measures with machine `Int#`/`Word#` sizes
     linked to an erased `Nat` index (via audited arithmetic axioms or
     erased-size views) will give O(1) machine-word measure arithmetic.
