# dependent-libraries

This repository hosts the core standard library monorepo for Dependent Haskell, organized as eight top-level Cabal packages:

- **`dependent-base`** (`dependent-base/`): core runtime datatypes, certified total operations, indexed vectors and lists, decision procedures, and proof combinators. Strictly `base`-only and buildable standalone.
- **`dependent-math`** (`dependent-math/`): isomorphisms and equivalences, order and relation theory, well-founded induction (`Acc`, `wfNat`, `measureWf`), algebraic structures with verified laws, join/meet-semilattices, bounded lattices, ordered monoids, fixed points (including invariant-guarded least and greatest Kleene iteration), abstract rewriting systems (erased and retained-endpoint Takahashi confluence, congruence and `All2` lifting), and category theory.
- **`dependent-containers`** (`dependent-containers/`): intrinsically verified sorted lists, zero-bit bound-indexed BST, balanced AVL, and Red-Black trees, zero-bit Leftist priority queues with verified `heapSort`, binary radix tries (`NatMap`/`NatSet`), big-endian machine-word Patricia tries (`IntMap`/`IntSet`), certified prefix tries (`Trie`), length-indexed banker's queues (`Queue`) and double-ended queues (`Deque`), size-indexed 2-3 finger trees, vertex-count-indexed finite directed/weighted graphs with verified BFS/Dijkstra paths, Kahn topological sort, and Kosaraju SCCs, ordered maps and sets, and certified rose trees.
- **`dependent-linear`** (`dependent-linear/`): dependent linear-type bridge built on [`linear-base`](https://github.com/tweag/linear-base), supplying `Consumable`/`Dupable`/`Movable` instances for `dependent-base` types (`Nat`, `Fin`, `LE`, `(:~:)`, `Vec`), length-indexed linear vectors (`LVec n a`), statically indexed linear state protocols (`LTrans`, token `Budget n`, one-shot `LinearChannel`, indexed `linearBracket`), and leak-free Rank-2 handle-counted regions (`Region`/`Handle`) and conservation-indexed resource pools (`Pool`/`Lease`).
- **`dependent-array`** (`dependent-array/`): length-indexed immutable arrays, linear mutable arrays (boxed `Array#` and unboxed `ByteArray#` `IntArray`), dimension-indexed 2D matrices (`Matrix`, unboxed `IntMatrix`, linear `MIntMatrix`), domain-indexed bit-packed sets (`BitSet`, linear `MBitSet`), positive-capacity linear circular ring buffers (`RingBuffer`), domain-indexed linear union-find (`DisjointSet`), length-indexed zero-copy byte slices (`ByteSlice`, linear `MByteBuffer`), capacity- and cursor-indexed linear byte buffers (`ByteBuffer`), and RFC 3629 validated UTF-8 text (`Utf8Text`) combining `-XDependentTypes` with `dependent-linear` / `linear-base` (`Ur` and linear `(a, b)`).
- **`dependent-transformers`** (`dependent-transformers/`): composable verified monad transformers (`IdentityT`, `ReaderT`, `StateT`, `ExceptT`, accumulating `WriterT`) with FunExt-free setoid monad laws, Moggi/Liang-Hudak-Jones transformer lifting laws, and Reader/Put-Get State/Exception/Writer algebraic laws.
- **`dependent-mtl`** (`dependent-mtl/`): lawful mtl-style capability classes (`LawfulMonadReader`, `LawfulMonadState`, `LawfulMonadError`, `LawfulMonadWriter`) with verified effect laws that lift automatically across arbitrary stacks of `IdentityT`, `ReaderT`, `StateT`, `ExceptT`, and `WriterT` without function extensionality.
- **`dependent-stm`** (`dependent-stm/`): zero-extra-dependency Software Transactional Memory primitives built directly on `GHC.Conc.Sync` from `base`, providing invariant-carrying transactional variables (`InvTVar`), transactional synchronizing cells (`DTMVar`), and capacity-indexed bounded FIFO queues (`DTBQueue`) enforcing positive capacity and `0 <= size <= cap` statically inside every transaction.

`dependent-base` follows the module organization of [`linear-base`](https://github.com/tweag/linear-base): modules re-export GHC `base` runtime datatypes directly (`Bool`, `Maybe`, `Either`, `(,)`, `[]`, `NonEmpty`, `Ordering`, `Void`, `(:~:)`, `(:~~:)`, `Sigma`, `Exists`) without wrapper types or data copying, and pair them with certified total operations and proof combinators.

All modules use `{-# LANGUAGE DependentTypes #-}` and ASCII GHC `base` identifiers. Ordinary Haskell modules (including `Haskell2010` modules without `-XDependentTypes`) can import `dependent-base` interfaces directly.

## Quick example

```haskell
{-# LANGUAGE DependentTypes #-}

module Example where

import Data.Nat.Dependent.Properties (plusZero)
import Prelude.Dependent

zeros :: foreach (n :: Nat) -> Vec Nat n
zeros Zero     = VNil
zeros (Succ n) = VCons Zero (zeros n)

-- Dependent (.) composes indexed producers and compound equality proofs
-- with constructors, lambdas, overloaded numerals, and certified functions.
zerosPlusOne :: foreach (n :: Nat) -> Vec Nat (plus 1 n)
zerosPlusOne = zeros . plus 1

plusZeroSucc :: foreach (n :: Nat) -> plus (Succ n) Zero :~: Succ n
plusZeroSucc = plusZero . Succ
```

## Module hierarchy

### `dependent-base`

| Module | Contents |
| --- | --- |
| `Prelude.Dependent` | Dependent prelude re-exporting `(.)`, `($)`, `base` types, `Nat`, `Fin`, `Vec`, `All`, `Sigma`, `Pack`, `(:~:)`, `Inspect`, and `DecEq` |
| `Data.Function.Dependent` | Dependent `(.)`, `composeDep`, `composeSigma`, `($)`, `applyDep`, `idDep`, `constDep`, `flipDep`, `on` |
| `Data.Type.Equality.Dependent` | `(:~:)`, `(:~~:)`, `cong`, `cong2`, `congApp`, `subst`, `rewrite`, `begin`, `stepEq`, `stepRefl`, `(===)`, `qed`, `Inspect`, `inspect` |
| `Data.Type.Ord.Dependent.Axioms` | Laws of `CmpNat` and `CmpSymbol`: the audited axioms `cmpNatFlip`, `cmpNatTrans`, `cmpSymbolFlip`, `cmpSymbolTrans`, and the solver-proved `cmpNatRefl`, `cmpNatEq`, `cmpSymbolRefl`, `cmpSymbolEq` |
| `Data.Decision` | `Void`, `absurd`, `Not`, `Iff`, `Dec`, `DecPred`, `DecRel`, `tBool`, `toWitness`, `fromWitness`, `decIff`, `decMap`, `Reflects`, `ReflectsBool`, `reflectsToDec`, `DecEq` |
| `Data.Bool.Dependent` | Certified `Bool` operations and Boolean algebra laws |
| `Data.Maybe.Dependent` | Certified `Maybe` operations, `mapMaybe`, `catMaybes`, and functor/round-trip laws |
| `Data.Either.Dependent` | Certified `Either` operations and sum isomorphism laws |
| `Data.Tuple.Dependent` | Certified pair projections, `swap`, `Iso`, and product/distributivity isomorphisms |
| `Data.Nat.Dependent` | Peano `Nat` with `Num`/`FromNatural` literals, `plus`, `mul`, `minus`, `minNat`, `maxNat`, `eqNat`, `LE`, `LTNat` |
| `Data.Nat.Dependent.Properties` | Semiring laws (`plusZero`, `plusSucc`, `plusAssoc`, `plusComm`, `mulDistribL`, `mulDistribR`, `mulAssoc`, `mulComm`), `compareNat` laws (`compareNatFlip`, `compareNatTrans`), and `decLE` |
| `Data.Ord.Dependent` | Certified `flipOrdering` |
| `Data.Fin.Dependent` | Bounded `Fin` indices, `mkFin`, `weakenFin`, `shiftFin`, `oppositeFin`, `absurdFinZero` |
| `Data.Vec.Dependent` | Length-indexed `Vec`, `SomeVec`, list boundary adapters, `lookupVec`, `tabulateVec`, `reverseVec` |
| `Data.Vec.Dependent.Properties` | `SplitVec`, `vconsCong`, `appendVecNilL`, `appendVecCons`, `appendVecNilR`, `appendVecAssoc`, `splitAtAppendVec` |
| `Data.List.Dependent` | Certified `size`, `append`, `shunt`, `reverseShunt`, `takeSize`, and `base` list operations |
| `Data.List.Dependent.Properties` | Length, append, map, zip, and `reverseShuntInvolutive` laws |
| `Data.List.Dependent.All` | Universal (`All`), existential (`Any`), and binary (`All2`) list predicates, `Elem`, positional `Lookup`, `Prefix`, `Drop`, `lookupAll`, `all2Lookup`, `decAll`, `decAll2`, `decAny`, `decElem` |
| `Data.List.NonEmpty.Dependent` | Certified `NonEmpty` operations (`headNE`, `tailNE`, `lengthNE`, `toListNE`, `appendNE`, `mapNE`, `reverseNE`), `AllNE`, `AnyNE`, and functor/length/append laws |
| `Data.Sigma.Dependent` | Retained dependent pairs (`Sigma`, `first`, `second`, `withSigma`, `mapSigma`, `currySigma`, `uncurrySigma`) |
| `Data.Exists.Dependent` | Erased existential packages (`Pack`, `(/\)`, `Witness`, `withExists`, `mapExists`, `uncurryExists`) |

### `dependent-math`

| Module | Contents |
| --- | --- |
| `Data.Iso.Dependent` | `Iff`, `Embed`, `Iso` (`MkIso`), `FunExt`, combinators (`isoRefl`, `isoSym`, `isoTrans`), structural congruences (`Either`, `(,)`, `Maybe`, `[]`, `Vec`), type-semiring isomorphisms, and exponential `Iff` equivalences |
| `Data.Relation.Dependent` | `Rel`, relation properties, `EquivalenceBundle`, `PreorderBundle`, `PartialOrderBundle`, `OrdW`, `NotGT`, `IsTotalOrder`, `TotalOrderBundle`, canonical `Nat`/`Bool`/`Ordering` total orders, and impredicative `Leibniz` equality |
| `Data.Nat.Order.Dependent` | Peano `LE`/`LTNat` order algebra, transitivity and weakening laws, constructive trichotomy (`Tri`) and dichotomy (`Dich`), constructive apartness (`Neq`), and additive order monotonicity |
| `Data.List.Env.Dependent` | `Thin`-indexed vector environments (`selectVec`, `selectVecId`, `selectVecComp`, `lookupSelectVec`, `selectVecMap`), scoped simultaneous substitutions (`Sub`, `lookupSub`, `selectSub`, `mapSub`, `tabulateSub`, `idSub`, `weakenSub`, `liftSub`, `singleSub`, `compSub`), and certified `Fin`-renaming substitutions (`renToSub`, `compFinSub`, `idFinSubL`, `idFinSubR`, `compFinSubAssoc`, `renToSubComp`) |
| `Data.List.Thinning.Dependent` | Indexed list lookup (`Lookup`, `lookupUnique`, `lookupDec`), structural length (`Len`), indexed insertion (`Insert`), de Bruijn / simplicial coface shifting and thickening (`shiftVar`, `thick`, `shiftVarShiftVar`, `thickShiftVar`, `shiftVarThick`, plus erased-index variants `shiftVarLtE`, `shiftVarGeE`, `shiftVarMonoLeE`, `shiftVarMonoLtE`, `shiftVarShiftVarE`, `thickLtE`, `thickGtE`), bounded `Fin` shifting and certified McBride thickening (`shiftFinAt`, `thickFin`, `thickFinEq`, `thickFinShift`, `shiftFinThick`, `ThickFinView`, `thickFinView`), and order-preserving injections (`Thin`, `IdThin`, `CofaceThin`, `idThinL`, `idThinR`, `compThinAssoc`, `thinFinId`, `thinFinComp`, `thinFinCoface`) |
| `Data.Lattice.FixedPoint.Dependent` | Finite-height Kleene / Knaster-Tarski least prefixed points (`leastPrefixedPoint`), dual greatest postfixed points (`greatestPostfixedPoint`), invariant-guarded least and greatest fixed points (`InvFiniteHeightSystem`, `invLeastPrefixedPoint`, `InvDualFiniteHeightSystem`, `invGreatestPostfixedPoint`) with slack-measure termination, soundness/minimality/maximality proofs, and pointwise list lifting (`ListLE`, `listSlack`) |
| `Data.Lattice.Order.Dependent` | Algebraic join-semilattices, meet-semilattices, bounded lattices, ordered monoids, induced partial orders (`JoinLE`, `MeetLE`), generic upper-bound/monotonicity/order-equivalence theorems, and canonical `Bool` and `Nat` (`maxNat`/`minNat`/`plus`) instances |
| `Data.Relation.Rewriting.Dependent` | Abstract Rewriting Systems: reflexive-transitive closure (`Star`), convertibility (`Conv`), joinability (`Join`), congruence and `All2` lifting (`starMapR`, `starMap2`, `starAll2`, `starAll2With`, `joinMap`, `joinMapR`, `joinImage`, `joinMap2`, `joinAll2`, `joinAll2With`), deterministic normal-form uniqueness, erased and retained-endpoint Takahashi complete-development confluence chains (`Triangle`/`TriangleR`, `Diamond`/`DiamondR`, `Strip`/`StripR`, `Confluent`/`ConfluentR`, `joinTrans`/`joinTransR`), sandwich confluence, and 0-or-1-step weak simulation lifting |
| `Data.Relation.WellFounded.Dependent` | Accessibility predicate (`Acc`, `WellFounded`), strong (course-of-values) induction (`accInd`, `strongInd`, `wfNat`, `strongIndNat`), and inverse-image / measure pullbacks (`InvImage`, `invImageAcc`, `invImageWf`, `measureWf`, `measureInd`) |
| `Data.Algebra.Dependent` | Law records (`IsSemigroup`, `IsMonoid`, `IsCommutativeMonoid`, `IsSemiring`), first-class bundles, homomorphisms (`IsSemigroupHom`, `IsMonoidHom`), generic laws (identity uniqueness, homomorphism composition), and canonical `Nat`/`Bool`/`[]`/`Ordering` instances |
| `Data.Category.Dependent` | `Category` class, `MorEq`/`IdMor`/`CompMor` open type families, `CatIso`, `Hask`, `Discrete`, `Preorder`, `Op`, `Prod`, erased-function `IsFunctor` and `IsNatTrans` bundles, and `Maybe`/`[]`/`Vec` functors and natural transformations |

### `dependent-containers`

| Module | Contents |
| --- | --- |
| `Data.List.Sorted.Dependent` | Comparator-polymorphic `Sorted`, `SortedList`, inductive `Perm`, `decSorted`, and certified insertion sort (`insertSortSorted`, `insertSortPerm`) |
| `Data.Tree.BST.Dependent` | Extended bounds (`Ext`, `cmpExt`), intrinsically bound-indexed `BST` with zero-bit `(~)` proofs (4-word node layout matching `PlainBST`), and the promotable `PlainBST` model with lookup laws (`lookupPlainEmpty`, `lookupPlainInsertSame`, `lookupPlainInsertOther`) |
| `Data.Tree.AVL.Dependent` | Intrinsically bound-indexed and height-balanced AVL trees (`AVL`, `Balance`, all four LL/LR/RL/RR rotations, single-object 5-word node layout with zero proof words) and height-erased `AVLMap` |
| `Data.Tree.RedBlack.Dependent` | Intrinsically bound-indexed, color-invariant, and black-height-balanced Red-Black trees (`RB`, Okasaki insertion, single-object 4-word node layout with zero-bit `(~)` proofs) and root-blackened `RBMap` |
| `Data.Heap.Dependent` | Intrinsically min-heap-ordered and rank-balanced Leftist priority queues (`LeftistHeap`, `MinHeap`, 4-word node layout with zero-bit `(~)` order/rank proofs, O(1) `findMin` and bound weakening, O(log n) `mergeHeap`/`insertHeap`/`deleteMin`, and O(n log n) verified `heapSort` returning `SortedList`) |
| `Data.NatMap.Dependent` | Canonical binary natural keys (`Pos`, `BinNat`), sparse O(log k) binary radix tries (`PosMap`, `NatMap`) with certified `lookupNat`/`insertNat`/`deleteNat`, pruning deletion, `adjustPos`/`adjustBin`/`adjustNat`, `unionWithPos`/`unionWithNat`, `foldrWithKeyPos`/`foldrWithKeyBin`/`foldrWithKeyNat`, and verified `Pos`/`BinNat`/`Nat` lookup specification laws |
| `Data.NatSet.Dependent` | Sparse O(log k) binary radix sets (`PosSet`, `NatSet`) with union, intersection, difference, pruning deletion, and verified propositional set-algebra laws |
| `Data.IntMap.Dependent` | Big-endian radix Patricia trie (`IntMap`) keyed by machine `Int` with statically non-empty internal `BinTree` nodes, O(min(n, W)) lookup/insert/delete/union/intersection/difference, signed ascending `toAscList`, and structural invariant verifier |
| `Data.IntSet.Dependent` | Big-endian radix Patricia set (`IntSet`) over machine `Int` keys backed by `Data.IntMap.Dependent` |
| `Data.Queue.Dependent` | Length-indexed purely functional Okasaki banker's queues (`Queue n a`, `SomeQueue`) with zero-bit `plus r f ~ n`, strict balance `LE r f`, O(1) worst-case `headQ`, O(1) amortized `snocQ`/`unconsQ`/`tailQ`, `mapQ`, `appendQ`, and `Vec`/list conversions |
| `Data.Deque.Dependent` | Length-indexed purely functional Okasaki banker's double-ended queues (`Deque n a`, `SomeDeque`) with symmetric non-empty front/rear ends, O(1) worst-case `headD`/`lastD`/`consD`, O(1) amortized `snocD`/`unconsD`/`unsnocD`, O(1)-swap `reverseD`, `mapD`, and `Vec`/list conversions |
| `Data.Sequence.Dependent` | Size-indexed 2-3 finger trees (`Seq`, `FingerTree`) with O(1) amortized `consSeq`/`snocSeq`/`viewLSeq`/`viewRSeq`, O(log(min(m, n))) `appendSeq`, `reverseSeq`, `splitAtSeq`/`takeSeq`/`dropSeq`, total non-empty `headSeq`/`lastSeq`, and O(log n) total bounds-checked `indexSeq` |
| `Data.Graph.Dependent` | Vertex-count-indexed finite directed graphs (`Graph n = Vec [Fin n] n`), certified edge (`Edge`) and directed path (`Path`) witnesses, constructive shortest-path BFS (`findPathGraph`), reachability (`reachableGraph`), graph reversal (`reverseGraph`), Kahn topological sort with certified DAG witnesses (`topSortGraph`, `TopOrder`, `topSortGraphCertified`, `topOrderNoCycle`, `hasCycleGraph`, `isValidTopOrder`), Kosaraju strongly connected components with verified condensation DAGs (`sccGraph`, `SccCondensation`, `sccCondensationGraph`), edge-labeled graphs with proof-producing BFS (`LabeledGraph`, `LabeledPath`, `findLabeledPath`, `foldLabeledPath`), and weighted graphs with constructive Dijkstra shortest paths (`WeightedGraph`, `WeightedPath`, `dijkstraGraph`) |
| `Data.Map.Dependent` | Intrinsically ordered finite maps (`Map`) backed by `BST` |
| `Data.Set.Dependent` | Intrinsically ordered finite sets (`Set`) backed by unit-valued `Map` |
| `Data.Tree.Dependent` | Certified rose trees (`Tree`), `AllTree`/`AnyTree` predicates and decision procedures, and verified size and functor laws |
| `Data.Trie.Dependent` | Comparator-driven prefix tries (`Trie k v`) with prefix subtrie queries (`subTrie`, `keysWithPrefixTrie`), compaction (`pruneTrie`), ascending traversal (`toAscListTrie`), and verified lookup/insert/delete/map laws (`lookupTrieEmpty`, `lookupTrieInsertSame`, `lookupTrieDeleteSame`, `lookupTrieMap`) |

### `dependent-linear`

| Module | Contents |
| --- | --- |
| `Data.Linear.Dependent` | Re-exports `linear-base` core combinators (`Ur`, `unur`, `mapUr`, `lift`, `lift2`, `Consumable`, `Dupable`, `Movable`, `lseq`, `dup2`, `dup3`, `Data.Tuple.Linear`) and supplies `Consumable`/`Dupable`/`Movable` instances for `Nat`, `Fin`, `LE`, `(:~:)`, and `Vec` |
| `Data.Vec.Linear.Dependent` | Length-indexed linear vectors (`LVec n a`) with `Consumable`, `Dupable`, `Movable`, and `Data.Functor.Linear.Functor` instances, total single-ownership `lHeadVec`/`lTailVec`/`lUnconsVec`/`lSnocVec`/`lAppendVec`/`lSplitAtVec`, linear `lZipVec`/`lUnzipVec`/`lZipWithVec`/`lFoldlVec`/`lFoldrVec`, `lSwapAtVec`/`lModifyAtVec`, and `Vec` bridge adapters |
| `Control.Linear.Protocol.Dependent` | Indexed linear state transitions (`LTrans`, `lReturn`, `lBind`/`(>>>=)`, `lThen`/`(>>>)`, `lGetState`, `lPutState`, `lModifyState`), statically tracked token budgets (`Budget n`, `withBudget`, `spendOne`, `spendMany`, `splitBudget`, `mergeBudget`, `finishBudget`), state-indexed one-shot channels (`ChanState`, `LinearChannel`, `withChannel`, `sendChannel`, `ackChannel`, `closeChannel`), and indexed `linearBracket` |
| `Control.Linear.Region.Dependent` | Leak-free Rank-2 handle-counted linear regions (`Region s open`, `Handle s a`, `withRegion`, `withSubRegion`, `allocHandle`/`readHandle`/`writeHandle`/`modifyHandle`/`swapHandle`/`freeHandle`) and conservation-indexed linear resource pools (`Pool s avail inUse a`, `Lease s a`, `withPool`, `checkoutPool`, `checkinPool`, `useLease`, `peekLease`) |

### `dependent-array`

| Module | Contents |
| --- | --- |
| `Data.Array.Mutable.Linear.Dependent` | Linearly owned length-indexed mutable arrays (`MArray n a`) using `linear-base` `Ur` and linear `(a, b)`, `allocArray`, `thaw`, `size`, zero-bounds-check `read`/`readIx`/`write`/`writeIx`/`modifyIx`/`swap`/`swapIx`, `fillWithIx`, and zero-copy safe `freeze` |
| `Data.Array.Linear.Dependent` | Unified linear mutable boxed (`LArray n a`) and unboxed (`LIntArray n`) arrays with `withLArray`/`withLIntArray`, `thawLArray`/`thawLIntArray`, O(1) `Fin`/`Ix` read/write/swap, zero-copy `freezeLArray`/`freezeLIntArray`, and in-place worst-case O(n log n) zero-allocation binary heapsort (`sortLIntArray`, `sortIntArray`), `reverseLIntArray`, and `isSortedLIntArray` |
| `Data.Array.Dependent` | Length-indexed immutable arrays (`Array n a`), machine-word verified indices (`Ix n`), `replicateArray`, `tabulateArray`, `tabulateIxArray`, `fromVec`/`fromVecArray`/`toVecArray`, `indexArray`/`indexArrayIx`/`indexArrayAt`, `foldlArray`, `mapArray`, `zipWithArray`, `reverseArray`, `updateArray`, bulk `appendArray`/`sliceArray`/`takeArray`/`dropArray`/`splitAtArray`, and audited equational specification laws (`ArrayIndexSpec`, `CertifiedArray`, `indexFromVec`, `indexMapArray`, `indexZipWithArray`, `indexUpdateArraySame`, `indexUpdateArrayOther`, `fromVecArrayCertified`, `replicateArrayCertified`, `tabulateArrayCertified`) |
| `Data.Array.Int.Dependent` | Length-indexed unboxed `Int` arrays (`IntArray n`, `ByteArray#`) and linear mutable `MIntArray n` (`MutableByteArray#`) with zero-bounds-check unboxed `Int#` reads/writes, zero-copy `freezeIntArray`, `sumIntArray`, `mapIntArray`, `zipWithIntArray`, `reverseIntArray`, and bulk `appendIntArray`/`sliceIntArray`/`takeIntArray`/`dropIntArray`/`splitAtIntArray` |
| `Data.Matrix.Dependent` | Dimension-indexed 2D matrices: boxed `Matrix rows cols a`, unboxed flat row-major `ByteArray#` `IntMatrix rows cols`, and linear mutable `MIntMatrix rows cols` with zero-bounds-check indexing, zero-copy `freezeIntMatrix`, `transposeIntMatrix`, `addIntMatrix`, `scaleIntMatrix`, `traceIntMatrix`, `matVecMulInt`, and static-dimension-checked `mulIntMatrix` |
| `Data.BitSet.Dependent` | Domain-indexed bit-packed sets (`BitSet n`, `ByteArray#`) and linear mutable bitsets (`MBitSet n`, `MutableByteArray#`) with O(1) zero-bounds-check bit queries/updates, hardware `popCnt#`, word-at-a-time set algebra (`unionBitSet`, `interBitSet`, `diffBitSet`, `xorBitSet`, `complementBitSet`, `isSubsetBitSet`), and zero-copy `freezeMBitSet` |
| `Data.RingBuffer.Dependent` | Positive-capacity-indexed linear circular ring buffers (`RingBuffer cap a`) enforcing `LTNat Zero cap` at allocation with O(1) double-ended `pushBackRing`/`pushFrontRing`/`popFrontRing`/`popBackRing`, `pushOverwriteRing`, logical `indexRing`, leak-free slot clearing, and zero reallocation |
| `Data.DisjointSet.Dependent` | Domain-indexed linear mutable union-find (`DisjointSet n`) backed by unboxed `MutableByteArray#` parent and rank arrays with iterative path halving (`findIx`/`findFin`), union-by-rank (`unionIx`/`unionFin`), O(1) `numComponents`, and `freezeComponents`, plus Nieuwenhuis-Oliveras proof-producing edge-labeled union-find (`ProofDisjointSet n e`, `UnionDir`, `UnionStep`, `UnionChain`, `unionWithLabelIx`/`unionWithLabelFin`, `findWithProofIx`/`findWithProofFin`, `foldUnionChain`) |
| `Data.ByteSlice.Dependent` | Length-indexed zero-copy `ByteArray#` slices (`ByteSlice n`) and linear mutable byte buffers (`MByteBuffer n`) with O(1) zero-copy `sliceBytes`/`takeBytes`/`dropBytes`/`splitAtBytes`, native `compareByteArrays#` equality/ordering, unboxed FNV-1a `hashBytes`, zero-bounds-check `indexWord8`/`indexWord8Ix`, and zero-copy `freezeMByteBuffer` |
| `Data.Buffer.Linear.Dependent` | Capacity- and cursor-indexed linear mutable byte buffers (`ByteBuffer pos cap`) backed by `MutableByteArray#` with compile-time overflow-free `writeWord8Buf`/`writeSliceBuf`/`writeUtf8Buf`/`fillWord8Buf`, O(1) `resetBuf` reuse, and zero-copy `freezeBuf` to `ByteSlice pos` |
| `Data.Text.UTF8.Dependent` | Length-indexed RFC 3629 validated UTF-8 text (`Utf8Text n`, `SomeUtf8Text`) as a zero-cost `newtype` over `ByteSlice n` with unboxed validation (`validateUtf8`), full 1–4-byte UTF-8 encoding/decoding (`fromStringUtf8`, `fromAsciiExactUtf8`, `toStringUtf8`, `foldlCharsUtf8`, `charLengthUtf8`, `isAsciiUtf8`), length-indexed `appendUtf8`, native `compareByteArrays#` `Eq`/`Ord` and `isPrefixOfUtf8`, and FNV-1a `hashUtf8` |

### `dependent-transformers`

| Module | Contents |
| --- | --- |
| `Control.Monad.Chain.Dependent` | Retained-argument-friendly chaining combinators for `Maybe` (`bindMaybeDep`, `(>>=?)`, `bindMaybeDep2`, `withMaybeDep`, `guardMaybe`, `decToMaybe`, `bindDecMaybe`), `Either` (`bindEitherDep`, `(>>=!)`, `bindEitherDep2`, `withEitherDep`, `noteMaybe`, `mapErrorEither`, `guardEither`, `decToEither`, `bindDecEither`), `Sigma` (`withSigmaMaybeDep`, `bindSigmaMaybeDep`, `bindSigmaEitherDep`), and `ExceptT` (`bindExceptTDep`) |
| `Control.Monad.Lawful.Dependent` | FunExt-free setoid monad (`LawfulMonad`) and transformer (`LawfulMonadTrans`) classes with erased `mLeftId`, `liftReturn`, and `mBindCongL`, type-level bridges (`MonadEq`, `PureOp`, `BindOp`, `LiftOp`), and verified base instances (`Identity`, `Maybe`, `Either`) |
| `Control.Monad.Trans.Identity.Dependent` | Verified `IdentityT` transformer with `LawfulMonad` and `LawfulMonadTrans` (`liftReturn`, `liftBind`) instances |
| `Control.Monad.Trans.Reader.Dependent` | Verified `ReaderT` transformer with pointwise `ReaderTEq`, `ask`/`asks`/`local`, lifting laws, and Reader algebraic laws (`localId`, `localComp`, `askLocal`, `askBindDrop`) |
| `Control.Monad.Trans.State.Dependent` | Verified `StateT` transformer with pointwise `StateTEq`, `get`/`put`/`gets`/`modify`/`evalStateT`/`execStateT`, lifting laws, and all four Put-Get laws (`putPut`, `putGet`, `getPut`, `getGet`) |
| `Control.Monad.Trans.Except.Dependent` | Verified `ExceptT` transformer with `ExceptTEq`, `throwE`/`catchE`, structured-error combinators (`withExceptT`, `noteExceptT`, `hoistEither`, `decExceptT`, `guardExceptT`, `exceptT`), lifting laws, exception algebraic laws (`throwBind`, `catchPure`, `catchThrow`, `catchAssoc`), and structured-error functor/lifting laws (`withExceptPure`, `withExceptThrow`, `withExceptId`, `withExceptComp`, `noteExceptNothing`, `noteExceptJust`, `hoistEitherLeft`, `hoistEitherRight`) |
| `Control.Monad.Trans.Writer.Dependent` | Verified accumulating `WriterT` transformer with `LawfulMonoid` (`[a]`, `Nat`), pointwise `WriterTEq`, `tell`/`listen`/`pass`/`runWriterT`/`execWriterT`, lifting laws, and Writer algebraic laws (`tellMempty`, `tellAppend`, `listenPure`, `listenTell`, `passPureId`) |

### `dependent-mtl`

| Module | Contents |
| --- | --- |
| `Control.Monad.Reader.Class.Dependent` | `LawfulMonadReader` (`mAsk`, `mAsks`, `mLocal`) with verified laws (`mrLocalId`, `mrLocalComp`, `mrAskLocal`, `mrAskBindDrop`) and lifting instances across `ReaderT`, `IdentityT`, `StateT`, `ExceptT`, and `WriterT` |
| `Control.Monad.State.Class.Dependent` | `LawfulMonadState` (`mGet`, `mPut`, `mGets`, `mModify`) with verified Put-Get laws (`msPutPut`, `msPutGet`, `msGetPut`, `msGetGet`) and lifting instances across `StateT`, `IdentityT`, `ReaderT`, `ExceptT`, and `WriterT` |
| `Control.Monad.Error.Class.Dependent` | `LawfulMonadError` (`mThrowError`, `mCatchError`) with verified exception laws (`meThrowBind`, `meCatchPure`, `meCatchThrow`, `meCatchAssoc`) and lifting instances across `Either`, `ExceptT`, `IdentityT`, `ReaderT`, `StateT`, and `WriterT` |
| `Control.Monad.Writer.Class.Dependent` | `LawfulMonadWriter` (`mWriter`, `mTell`, `mListen`, `mPass`) with verified Writer laws (`mwTellMempty`, `mwTellAppend`, `mwListenPure`, `mwListenTell`, `mwPassPureId`) and lifting instances across `WriterT`, `IdentityT`, `ReaderT`, `StateT`, and `ExceptT` |

### `dependent-stm`

| Module | Contents |
| --- | --- |
| `Control.Concurrent.STM.Dependent` | Umbrella re-exporting `STM`, `TVar`, `atomically`, `retry`, `orElse`, `InvTVar`, `DTMVar`, and `DTBQueue` |
| `Control.Concurrent.STM.Invariant.Dependent` | `checkSTM`, invariant-carrying `InvTVar a p` (`newInvTVar`, `readInvTVar`, `writeInvTVar`, `modifyInvTVar`, `stateInvTVar`, `waitUntilInvTVar`, `waitUpdateInvTVar`), and synchronizing `DTMVar` |
| `Control.Concurrent.STM.TBQueue.Dependent` | Capacity-indexed two-list FIFO `DTBQueue cap a` requiring `LTNat Zero cap` at creation and preserving `LE sz cap` inside every STM transaction (`writeDTBQueue`, `readDTBQueue`, `tryWriteDTBQueue`, `tryReadDTBQueue`, `peekDTBQueue`, `lengthDTBQueue`, `capacityDTBQueue`, `isEmptyDTBQueue`, `isFullDTBQueue`, `flushDTBQueue`) |

## Building and testing

Build and run all packages and test suites with a Dependent Haskell GHC compiler:

```bash
cabal build --with-compiler=/path/to/ghc all
cabal test --with-compiler=/path/to/ghc all
cabal haddock --with-compiler=/path/to/ghc --with-haddock=/path/to/haddock \
  --haddock-hyperlink-source --haddock-quickjump all
```

`dependent-base` also builds standalone without `dependent-math` or `dependent-containers`:

```bash
cabal test --with-compiler=/path/to/ghc dependent-base
```

## Roadmap

### Efficient code extraction and fusion

- See [docs/fusion-and-extraction.md](docs/fusion-and-extraction.md) for `-O2` Core and rule-firing measurements covering shortcut list fusion (`build`/`foldr` alongside certified equations) and erased-proof runtime extraction.
- Next steps: machine-word (`Int#`/`Word#`) cached measures behind erased `Nat` indices, zero-bit/erased proof fields in retained constructors, and fusion-preserving certified list pipelines.

### `dependent-math` next additions

- **Rings, modules, and vector-space laws**: additive groups (`IsGroup`, `IsAbelianGroup`), rings (`IsRing`), and certified homomorphisms extending `Data.Algebra.Dependent`.

### `dependent-containers` next additions

- **Balanced `Map`/`Set` migration and deletion**: expose `AVL` and `RedBlack` deletion and set operations (`union`, `intersection`, `difference`).
- **O(log(min(m, n))) `splitAtSeq` and machine-word measures**: upgrade `Data.Sequence.Dependent` splitting to logarithmic `splitTree` and pair `Int#` cached sizes with erased `Nat` indices.

### Future packages

- **Primitive arrays (`dependent-array` expansion)**: `Prim`-polymorphic unboxed `ByteArray#` arrays (`Double`, `Word`, `Int64`) and O(1) in-place sorting/partitioning.
- **Monad transformer expansion (`dependent-transformers`, `dependent-mtl`)**: `RWST`, `ContT`, and `LawfulMonadRWS` / `LawfulMonadCont` capability lifts.
- **STM expansion (`dependent-stm`)**: transactional arrays (`DTArray`), broadcast channels (`DTChan`), and multi-variable relational invariants across `InvTVar` groups.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
