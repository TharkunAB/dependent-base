{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Trusted primop core for domain-indexed linear mutable disjoint-set
(union-find) structures ('DisjointSet') backed by unboxed 'MutableByteArray#'
parent and rank arrays, with iterative path halving, union-by-rank, O(1)
connected-component tracking, and zero runtime bounds checks.
-}
module Data.DisjointSet.Dependent.Internal (
    DisjointSet (..),
    allocDisjointSet,
    mkDisjointIx,
    sizeDisjointSet,
    numComponents,
    findIx,
    findFin,
    sameSetIx,
    sameSetFin,
    unionIx,
    unionFin,
    freezeComponents,
    consumeDisjointSet,

    -- * Proof-producing edge-labeled union-find
    UnionDir (..),
    UnionStep (..),
    ProofDisjointSet (..),
    allocProofDisjointSet,
    sizeProofDisjointSet,
    numProofComponents,
    findProofRootIx,
    findProofRootFin,
    sameProofSetIx,
    sameProofSetFin,
    unionWithLabelIx,
    unionWithLabelFin,
    findWithProofIx,
    consumeProofDisjointSet,
) where

import Data.Array.Dependent.Internal (Ix (..), finToIx, natToInt#)
import Data.Array.Int.Dependent.Internal (IntArray (..))
import Data.Fin.Dependent (Fin)
import Data.Kind (Type)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (Nat)
import Foreign.Storable (sizeOf)
import GHC.Exts (
    Int (..),
    Int#,
    MutableArray#,
    MutableByteArray#,
    RealWorld,
    State#,
    newArray#,
    newByteArray#,
    readArray#,
    readIntArray#,
    runRW#,
    unsafeFreezeByteArray#,
    writeArray#,
    writeIntArray#,
    (*#),
    (+#),
    (-#),
    (<#),
    (<=#),
    (==#),
    (>#),
    (>=#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Bool (..), Eq (..), Maybe (..), Show, error, map, otherwise, reverse, ($), (++))

{- Note [Unboxed linear union-find invariants]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A @DisjointSet n@ maintains:
- @n# :: Int#@ equal to @natToInt# n@;
- @comps# :: Int#@ tracking the exact number of disjoint components (@0 <= comps# <= n#@);
- @parent# :: MutableByteArray# RealWorld@ storing @n#@ machine 'Int' parent indices in @0 .. n#-1@;
- @rank# :: MutableByteArray# RealWorld@ storing @n#@ upper-bound tree ranks.

Every 'Ix n' index is statically guaranteed in @0 .. n#-1@, and every parent
pointer written by initialization or 'unionIx' stays within @0 .. n#-1@.
'findRootLoop#' performs single-pass iterative path halving (setting each
traversed node's parent to its grandparent), achieving inverse-Ackermann
O(alpha(n)) amortized cost with zero heap allocation and zero bounds checks.
-}

-- | Linearly owned domain-indexed union-find forest over @0 .. n-1@.
type role DisjointSet nominal
data DisjointSet (n :: Nat)
    = UnsafeMkDisjointSet !Int# !Int# !(MutableByteArray# RealWorld) !(MutableByteArray# RealWorld)

intSizeBytes# :: () -> Int#
intSizeBytes# () = case sizeOf (0 :: Int) of
    I# sz# -> sz#
{-# INLINE intSizeBytes# #-}

initDisjointLoop# ::
    MutableByteArray# RealWorld ->
    MutableByteArray# RealWorld ->
    Int# ->
    Int# ->
    State# RealWorld ->
    State# RealWorld
initDisjointLoop# parent# rank# n# i# s
    | 1# <- i# <# n# =
        case writeIntArray# parent# i# i# s of
            s1 -> case writeIntArray# rank# i# 0# s1 of
                s2 -> initDisjointLoop# parent# rank# n# (i# +# 1#) s2
    | otherwise = s

findRootLoop# ::
    MutableByteArray# RealWorld ->
    Int# ->
    State# RealWorld ->
    (# State# RealWorld, Int# #)
findRootLoop# parent# x# s0 =
    case readIntArray# parent# x# s0 of
        (# s1, p# #) ->
            case readIntArray# parent# p# s1 of
                (# s2, gp# #) ->
                    case gp# ==# p# of
                        1# -> (# s2, p# #)
                        _ -> case writeIntArray# parent# x# gp# s2 of
                            s3 -> findRootLoop# parent# gp# s3

freezeRootsLoop# ::
    MutableByteArray# RealWorld ->
    MutableByteArray# RealWorld ->
    Int# ->
    Int# ->
    State# RealWorld ->
    State# RealWorld
freezeRootsLoop# parent# dst# n# i# s0
    | 1# <- i# <# n# =
        case findRootLoop# parent# i# s0 of
            (# s1, root# #) ->
                case writeIntArray# dst# i# root# s1 of
                    s2 -> freezeRootsLoop# parent# dst# n# (i# +# 1#) s2
    | otherwise = s0

-- | Allocate a fresh linear union-find structure of @n@ singleton components.
allocDisjointSet ::
    forall r.
    foreach (n :: Nat) ->
    (DisjointSet n %1 -> Ur r) %1 ->
    r
allocDisjointSet n k =
    let n# = natToInt# n
        bytes# = n# *# intSizeBytes# ()
        !ds = runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, parent# #) ->
                    case newByteArray# bytes# s1 of
                        (# s2, rank# #) ->
                            case initDisjointLoop# parent# rank# n# 0# s2 of
                                _ -> UnsafeMkDisjointSet n# n# parent# rank#
     in case k ds of
            Ur res -> res
{-# INLINE allocDisjointSet #-}

-- | Validate a runtime 'Int' against a disjoint-set domain @0 .. n-1@.
mkDisjointIx :: Int -> DisjointSet n %1 -> (Ur (Maybe (Ix n)), DisjointSet n)
mkDisjointIx i = unsafeCoerce (mkDisjointIxUnrestricted i)
{-# INLINE mkDisjointIx #-}

mkDisjointIxUnrestricted :: Int -> DisjointSet n -> (Ur (Maybe (Ix n)), DisjointSet n)
mkDisjointIxUnrestricted (I# i#) ds@(UnsafeMkDisjointSet n# _ _ _) =
    case i# >=# 0# of
        1# -> case i# <# n# of
            1# -> (Ur (Just (UnsafeMkIx i#)), ds)
            _ -> (Ur Nothing, ds)
        _ -> (Ur Nothing, ds)
{-# INLINE mkDisjointIxUnrestricted #-}

-- | Read the total number of elements @n@ in O(1).
sizeDisjointSet :: DisjointSet n %1 -> (Ur Int, DisjointSet n)
sizeDisjointSet = unsafeCoerce sizeDisjointSetUnrestricted
{-# INLINE sizeDisjointSet #-}

sizeDisjointSetUnrestricted :: DisjointSet n -> (Ur Int, DisjointSet n)
sizeDisjointSetUnrestricted ds@(UnsafeMkDisjointSet n# _ _ _) = (Ur (I# n#), ds)
{-# INLINE sizeDisjointSetUnrestricted #-}

-- | Read the current number of disjoint connected components in O(1).
numComponents :: DisjointSet n %1 -> (Ur Int, DisjointSet n)
numComponents = unsafeCoerce numComponentsUnrestricted
{-# INLINE numComponents #-}

numComponentsUnrestricted :: DisjointSet n -> (Ur Int, DisjointSet n)
numComponentsUnrestricted ds@(UnsafeMkDisjointSet _ comps# _ _) = (Ur (I# comps#), ds)
{-# INLINE numComponentsUnrestricted #-}

-- | Find the canonical representative of a verified index with path halving.
findIx :: Ix n -> DisjointSet n %1 -> (Ur (Ix n), DisjointSet n)
findIx i = unsafeCoerce (findIxUnrestricted i)
{-# INLINE findIx #-}

findIxUnrestricted :: Ix n -> DisjointSet n -> (Ur (Ix n), DisjointSet n)
findIxUnrestricted (UnsafeMkIx x#) ds@(UnsafeMkDisjointSet _ _ parent# _) =
    runRW# $ \s0 ->
        case findRootLoop# parent# x# s0 of
            (# _, root# #) -> (Ur (UnsafeMkIx root#), ds)
{-# INLINE findIxUnrestricted #-}

-- | Find the canonical representative of a 'Fin' index with path halving.
findFin :: Fin n -> DisjointSet n %1 -> (Ur (Ix n), DisjointSet n)
findFin i = findIx (finToIx i)
{-# INLINE findFin #-}

-- | Check whether two verified indices belong to the same connected component.
sameSetIx :: Ix n -> Ix n -> DisjointSet n %1 -> (Ur Bool, DisjointSet n)
sameSetIx i j = unsafeCoerce (sameSetIxUnrestricted i j)
{-# INLINE sameSetIx #-}

sameSetIxUnrestricted :: Ix n -> Ix n -> DisjointSet n -> (Ur Bool, DisjointSet n)
sameSetIxUnrestricted (UnsafeMkIx x#) (UnsafeMkIx y#) ds@(UnsafeMkDisjointSet _ _ parent# _) =
    runRW# $ \s0 ->
        case findRootLoop# parent# x# s0 of
            (# s1, rx# #) ->
                case findRootLoop# parent# y# s1 of
                    (# _, ry# #) ->
                        case rx# ==# ry# of
                            1# -> (Ur True, ds)
                            _ -> (Ur False, ds)
{-# INLINE sameSetIxUnrestricted #-}

-- | Check whether two 'Fin' indices belong to the same connected component.
sameSetFin :: Fin n -> Fin n -> DisjointSet n %1 -> (Ur Bool, DisjointSet n)
sameSetFin i j = sameSetIx (finToIx i) (finToIx j)
{-# INLINE sameSetFin #-}

{- | Merge the components of two verified indices using union-by-rank.
Returns 'True' when two distinct components were merged and 'False' when
both indices were already in the same component.
-}
unionIx :: Ix n -> Ix n -> DisjointSet n %1 -> (Ur Bool, DisjointSet n)
unionIx i j = unsafeCoerce (unionIxUnrestricted i j)
{-# INLINE unionIx #-}

unionIxUnrestricted :: Ix n -> Ix n -> DisjointSet n -> (Ur Bool, DisjointSet n)
unionIxUnrestricted (UnsafeMkIx x#) (UnsafeMkIx y#) ds@(UnsafeMkDisjointSet n# comps# parent# rank#) =
    runRW# $ \s0 ->
        case findRootLoop# parent# x# s0 of
            (# s1, rx# #) ->
                case findRootLoop# parent# y# s1 of
                    (# s2, ry# #) ->
                        case rx# ==# ry# of
                            1# -> (Ur False, ds)
                            _ ->
                                case readIntArray# rank# rx# s2 of
                                    (# s3, rkx# #) ->
                                        case readIntArray# rank# ry# s3 of
                                            (# s4, rky# #) ->
                                                case rkx# <# rky# of
                                                    1# ->
                                                        case writeIntArray# parent# rx# ry# s4 of
                                                            _ -> (Ur True, UnsafeMkDisjointSet n# (comps# -# 1#) parent# rank#)
                                                    _ ->
                                                        case rkx# ># rky# of
                                                            1# ->
                                                                case writeIntArray# parent# ry# rx# s4 of
                                                                    _ -> (Ur True, UnsafeMkDisjointSet n# (comps# -# 1#) parent# rank#)
                                                            _ ->
                                                                case writeIntArray# parent# ry# rx# s4 of
                                                                    s5 -> case writeIntArray# rank# rx# (rkx# +# 1#) s5 of
                                                                        _ -> (Ur True, UnsafeMkDisjointSet n# (comps# -# 1#) parent# rank#)
{-# INLINE unionIxUnrestricted #-}

-- | Merge the components of two 'Fin' indices using union-by-rank.
unionFin :: Fin n -> Fin n -> DisjointSet n %1 -> (Ur Bool, DisjointSet n)
unionFin i j = unionIx (finToIx i) (finToIx j)
{-# INLINE unionFin #-}

{- | Consume the linear disjoint-set structure and return an immutable
'IntArray' mapping every element @0 .. n-1@ to its canonical root index.
-}
freezeComponents :: DisjointSet n %1 -> Ur (IntArray n)
freezeComponents = unsafeCoerce freezeComponentsUnrestricted
{-# INLINE freezeComponents #-}

freezeComponentsUnrestricted :: DisjointSet n -> Ur (IntArray n)
freezeComponentsUnrestricted (UnsafeMkDisjointSet n# _ parent# _) =
    let bytes# = n# *# intSizeBytes# ()
     in runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, dst# #) ->
                    case freezeRootsLoop# parent# dst# n# 0# s1 of
                        s2 -> case unsafeFreezeByteArray# dst# s2 of
                            (# _, ba# #) -> Ur (UnsafeMkIntArray ba#)
{-# INLINE freezeComponentsUnrestricted #-}

-- | Consume and discard a linear disjoint-set handle.
consumeDisjointSet :: DisjointSet n %1 -> Ur ()
consumeDisjointSet = unsafeCoerce consumeDisjointSetUnrestricted
{-# INLINE consumeDisjointSet #-}

consumeDisjointSetUnrestricted :: DisjointSet n -> Ur ()
consumeDisjointSetUnrestricted _ = Ur ()
{-# INLINE consumeDisjointSetUnrestricted #-}

{- Note [Proof-producing union-find forest]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'ProofDisjointSet' implements a Nieuwenhuis-Oliveras proof-producing union-find
forest over @0 .. n-1@ with edge labels of type @e@. Instead of destructive path
compression, each union links the smaller component into the larger one by
re-rooting the smaller tree at the union endpoint and recording the exact
directed edge @(x, y, label)@.

- Every union preserves the invariant that each tree edge corresponds to an
  exact @unionWithLabel@ call with its recorded orientation ('UnionFwd' or
  'UnionBwd') and label.
- Because re-rooting only operates on the smaller component, each node's
  component size at least doubles whenever it is re-rooted, yielding O(n log n)
  total re-rooting work across any sequence of unions.
- 'findWithProofIx' walks both endpoints up to their roots, strips their shared
  root suffix down to the lowest common ancestor (LCA), and reverses the second
  leg to produce a simple, cycle-free proof path of oriented 'UnionStep's.
-}

-- | Orientation of a recorded union step along a proof path.
data UnionDir
    = UnionFwd
    | UnionBwd
    deriving (Eq, Show)

-- | One oriented edge-labeled union step from 'stepFrom' to 'stepTo'.
data UnionStep (n :: Nat) (e :: Type) = MkUnionStep
    { stepFrom :: !(Ix n)
    , stepTo :: !(Ix n)
    , stepDir :: !UnionDir
    , stepLabel :: e
    }

-- | Linearly owned domain-indexed proof-producing union-find forest over @0 .. n-1@.
data ProofDisjointSet (n :: Nat) (e :: Type)
    = UnsafeMkProofDisjointSet
        !Int#
        !Int#
        !(MutableByteArray# RealWorld)
        !(MutableByteArray# RealWorld)
        !(MutableByteArray# RealWorld)
        !(MutableArray# RealWorld e)

flipDir# :: Int# -> Int#
flipDir# 0# = 1#
flipDir# _ = 0#
{-# INLINE flipDir# #-}

intToUnionDir :: Int# -> UnionDir
intToUnionDir 0# = UnionFwd
intToUnionDir _ = UnionBwd
{-# INLINE intToUnionDir #-}

flipUnionDir :: UnionDir -> UnionDir
flipUnionDir UnionFwd = UnionBwd
flipUnionDir UnionBwd = UnionFwd
{-# INLINE flipUnionDir #-}

flipUnionStep :: UnionStep n e -> UnionStep n e
flipUnionStep (MkUnionStep from to dir lbl) = MkUnionStep to from (flipUnionDir dir) lbl
{-# INLINE flipUnionStep #-}

initProofLoop# ::
    MutableByteArray# RealWorld ->
    MutableByteArray# RealWorld ->
    MutableByteArray# RealWorld ->
    Int# ->
    Int# ->
    State# RealWorld ->
    State# RealWorld
initProofLoop# parent# size# dir# n# i# s
    | 1# <- i# <# n# =
        case writeIntArray# parent# i# i# s of
            s1 -> case writeIntArray# size# i# 1# s1 of
                s2 -> case writeIntArray# dir# i# 0# s2 of
                    s3 -> initProofLoop# parent# size# dir# n# (i# +# 1#) s3
    | otherwise = s

findProofRootLoop# ::
    MutableByteArray# RealWorld ->
    Int# ->
    State# RealWorld ->
    (# State# RealWorld, Int# #)
findProofRootLoop# parent# x# s0 =
    case readIntArray# parent# x# s0 of
        (# s1, p# #) ->
            case p# ==# x# of
                1# -> (# s1, x# #)
                _ -> findProofRootLoop# parent# p# s1

reRootProof# ::
    forall e.
    MutableByteArray# RealWorld ->
    MutableByteArray# RealWorld ->
    MutableArray# RealWorld e ->
    Int# ->
    State# RealWorld ->
    State# RealWorld
reRootProof# parent# dir# labels# u# s0 =
    case readIntArray# parent# u# s0 of
        (# s1, p# #) ->
            case p# ==# u# of
                1# -> s1
                _ ->
                    case readIntArray# dir# u# s1 of
                        (# s2, d# #) ->
                            case readArray# labels# u# s2 of
                                (# s3, lbl #) ->
                                    case writeIntArray# parent# u# u# s3 of
                                        s4 -> case writeIntArray# dir# u# 0# s4 of
                                            s5 -> go p# u# (flipDir# d#) lbl s5
  where
    go :: Int# -> Int# -> Int# -> e -> State# RealWorld -> State# RealWorld
    go cur# prev# inDir# inLbl s =
        case readIntArray# parent# cur# s of
            (# s1, next# #) ->
                case next# ==# cur# of
                    1# ->
                        case writeIntArray# parent# cur# prev# s1 of
                            s2 -> case writeIntArray# dir# cur# inDir# s2 of
                                s3 -> writeArray# labels# cur# inLbl s3
                    _ ->
                        case readIntArray# dir# cur# s1 of
                            (# s2, dNext# #) ->
                                case readArray# labels# cur# s2 of
                                    (# s3, lNext #) ->
                                        case writeIntArray# parent# cur# prev# s3 of
                                            s4 -> case writeIntArray# dir# cur# inDir# s4 of
                                                s5 -> case writeArray# labels# cur# inLbl s5 of
                                                    s6 -> go next# cur# (flipDir# dNext#) lNext s6

collectUpSteps# ::
    forall n e.
    MutableByteArray# RealWorld ->
    MutableByteArray# RealWorld ->
    MutableArray# RealWorld e ->
    Int# ->
    [UnionStep n e] ->
    State# RealWorld ->
    (# State# RealWorld, Int#, [UnionStep n e] #)
collectUpSteps# parent# dir# labels# cur# acc s0 =
    case readIntArray# parent# cur# s0 of
        (# s1, p# #) ->
            case p# ==# cur# of
                1# -> (# s1, cur#, reverse acc #)
                _ ->
                    case readIntArray# dir# cur# s1 of
                        (# s2, d# #) ->
                            case readArray# labels# cur# s2 of
                                (# s3, lbl #) ->
                                    let step = MkUnionStep (UnsafeMkIx cur#) (UnsafeMkIx p#) (intToUnionDir d#) lbl
                                     in collectUpSteps# parent# dir# labels# p# (step : acc) s3

stripCommonRootSuffix :: [UnionStep n e] -> [UnionStep n e] -> ([UnionStep n e], [UnionStep n e])
stripCommonRootSuffix (s1 : r1) (s2 : r2) =
    case (stepFrom s1, stepFrom s2) of
        (UnsafeMkIx a#, UnsafeMkIx b#) ->
            case a# ==# b# of
                1# -> stripCommonRootSuffix r1 r2
                _ -> (s1 : r1, s2 : r2)
stripCommonRootSuffix xs ys = (xs, ys)

-- | Allocate a fresh proof-producing linear union-find forest of @n@ singleton components.
allocProofDisjointSet ::
    forall e r.
    foreach (n :: Nat) ->
    (ProofDisjointSet n e %1 -> Ur r) %1 ->
    r
allocProofDisjointSet n k =
    let n# = natToInt# n
        bytes# = n# *# intSizeBytes# ()
        !ds = runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, parent# #) ->
                    case newByteArray# bytes# s1 of
                        (# s2, size# #) ->
                            case newByteArray# bytes# s2 of
                                (# s3, dir# #) ->
                                    case newArray# n# (error "Data.DisjointSet.Dependent: root has no parent edge label") s3 of
                                        (# s4, labels# #) ->
                                            case initProofLoop# parent# size# dir# n# 0# s4 of
                                                _ -> UnsafeMkProofDisjointSet n# n# parent# size# dir# labels#
     in case k ds of
            Ur res -> res
{-# INLINE allocProofDisjointSet #-}

-- | Read the total number of elements @n@ of a 'ProofDisjointSet' in O(1).
sizeProofDisjointSet :: ProofDisjointSet n e %1 -> (Ur Int, ProofDisjointSet n e)
sizeProofDisjointSet = unsafeCoerce sizeProofDisjointSetUnrestricted
{-# INLINE sizeProofDisjointSet #-}

sizeProofDisjointSetUnrestricted :: ProofDisjointSet n e -> (Ur Int, ProofDisjointSet n e)
sizeProofDisjointSetUnrestricted ds@(UnsafeMkProofDisjointSet n# _ _ _ _ _) = (Ur (I# n#), ds)
{-# INLINE sizeProofDisjointSetUnrestricted #-}

-- | Read the current number of disjoint components in a 'ProofDisjointSet' in O(1).
numProofComponents :: ProofDisjointSet n e %1 -> (Ur Int, ProofDisjointSet n e)
numProofComponents = unsafeCoerce numProofComponentsUnrestricted
{-# INLINE numProofComponents #-}

numProofComponentsUnrestricted :: ProofDisjointSet n e -> (Ur Int, ProofDisjointSet n e)
numProofComponentsUnrestricted ds@(UnsafeMkProofDisjointSet _ comps# _ _ _ _) = (Ur (I# comps#), ds)
{-# INLINE numProofComponentsUnrestricted #-}

-- | Find the current proof-tree root representative of a verified index.
findProofRootIx :: Ix n -> ProofDisjointSet n e %1 -> (Ur (Ix n), ProofDisjointSet n e)
findProofRootIx i = unsafeCoerce (findProofRootIxUnrestricted i)
{-# INLINE findProofRootIx #-}

findProofRootIxUnrestricted :: Ix n -> ProofDisjointSet n e -> (Ur (Ix n), ProofDisjointSet n e)
findProofRootIxUnrestricted (UnsafeMkIx x#) ds@(UnsafeMkProofDisjointSet _ _ parent# _ _ _) =
    runRW# $ \s0 ->
        case findProofRootLoop# parent# x# s0 of
            (# _, root# #) -> (Ur (UnsafeMkIx root#), ds)
{-# INLINE findProofRootIxUnrestricted #-}

-- | Find the current proof-tree root representative of a 'Fin' index.
findProofRootFin :: Fin n -> ProofDisjointSet n e %1 -> (Ur (Ix n), ProofDisjointSet n e)
findProofRootFin i = findProofRootIx (finToIx i)
{-# INLINE findProofRootFin #-}

-- | Check whether two verified indices belong to the same component in a 'ProofDisjointSet'.
sameProofSetIx :: Ix n -> Ix n -> ProofDisjointSet n e %1 -> (Ur Bool, ProofDisjointSet n e)
sameProofSetIx i j = unsafeCoerce (sameProofSetIxUnrestricted i j)
{-# INLINE sameProofSetIx #-}

sameProofSetIxUnrestricted :: Ix n -> Ix n -> ProofDisjointSet n e -> (Ur Bool, ProofDisjointSet n e)
sameProofSetIxUnrestricted (UnsafeMkIx x#) (UnsafeMkIx y#) ds@(UnsafeMkProofDisjointSet _ _ parent# _ _ _) =
    runRW# $ \s0 ->
        case findProofRootLoop# parent# x# s0 of
            (# s1, rx# #) ->
                case findProofRootLoop# parent# y# s1 of
                    (# _, ry# #) ->
                        case rx# ==# ry# of
                            1# -> (Ur True, ds)
                            _ -> (Ur False, ds)
{-# INLINE sameProofSetIxUnrestricted #-}

-- | Check whether two 'Fin' indices belong to the same component in a 'ProofDisjointSet'.
sameProofSetFin :: Fin n -> Fin n -> ProofDisjointSet n e %1 -> (Ur Bool, ProofDisjointSet n e)
sameProofSetFin i j = sameProofSetIx (finToIx i) (finToIx j)
{-# INLINE sameProofSetFin #-}

{- | Merge the components of @i@ and @j@ with edge label @lbl@.
Returns 'True' when two distinct components were merged and 'False' when
both indices were already in the same component.
-}
unionWithLabelIx :: Ix n -> Ix n -> e -> ProofDisjointSet n e %1 -> (Ur Bool, ProofDisjointSet n e)
unionWithLabelIx i j lbl = unsafeCoerce (unionWithLabelIxUnrestricted i j lbl)
{-# INLINE unionWithLabelIx #-}

unionWithLabelIxUnrestricted ::
    Ix n ->
    Ix n ->
    e ->
    ProofDisjointSet n e ->
    (Ur Bool, ProofDisjointSet n e)
unionWithLabelIxUnrestricted
    (UnsafeMkIx x#)
    (UnsafeMkIx y#)
    lbl
    ds@(UnsafeMkProofDisjointSet n# comps# parent# size# dir# labels#) =
        runRW# $ \s0 ->
            case findProofRootLoop# parent# x# s0 of
                (# s1, rx# #) ->
                    case findProofRootLoop# parent# y# s1 of
                        (# s2, ry# #) ->
                            case rx# ==# ry# of
                                1# -> (Ur False, ds)
                                _ ->
                                    case readIntArray# size# rx# s2 of
                                        (# s3, sx# #) ->
                                            case readIntArray# size# ry# s3 of
                                                (# s4, sy# #) ->
                                                    case sx# <=# sy# of
                                                        1# ->
                                                            case reRootProof# parent# dir# labels# x# s4 of
                                                                s5 -> case writeIntArray# parent# x# y# s5 of
                                                                    s6 -> case writeIntArray# dir# x# 0# s6 of
                                                                        s7 -> case writeArray# labels# x# lbl s7 of
                                                                            s8 -> case writeIntArray# size# ry# (sx# +# sy#) s8 of
                                                                                _ -> (Ur True, UnsafeMkProofDisjointSet n# (comps# -# 1#) parent# size# dir# labels#)
                                                        _ ->
                                                            case reRootProof# parent# dir# labels# y# s4 of
                                                                s5 -> case writeIntArray# parent# y# x# s5 of
                                                                    s6 -> case writeIntArray# dir# y# 1# s6 of
                                                                        s7 -> case writeArray# labels# y# lbl s7 of
                                                                            s8 -> case writeIntArray# size# rx# (sx# +# sy#) s8 of
                                                                                _ -> (Ur True, UnsafeMkProofDisjointSet n# (comps# -# 1#) parent# size# dir# labels#)
{-# INLINE unionWithLabelIxUnrestricted #-}

-- | Merge the components of two 'Fin' indices with edge label @lbl@.
unionWithLabelFin :: Fin n -> Fin n -> e -> ProofDisjointSet n e %1 -> (Ur Bool, ProofDisjointSet n e)
unionWithLabelFin i j lbl = unionWithLabelIx (finToIx i) (finToIx j) lbl
{-# INLINE unionWithLabelFin #-}

{- | Explain why @i@ and @j@ are unified by returning the simple LCA-trimmed
path of oriented 'UnionStep's connecting @i@ to @j@, or 'Nothing' if they lie
in distinct components.
-}
findWithProofIx :: Ix n -> Ix n -> ProofDisjointSet n e %1 -> (Ur (Maybe [UnionStep n e]), ProofDisjointSet n e)
findWithProofIx i j = unsafeCoerce (findWithProofIxUnrestricted i j)
{-# INLINE findWithProofIx #-}

findWithProofIxUnrestricted ::
    Ix n ->
    Ix n ->
    ProofDisjointSet n e ->
    (Ur (Maybe [UnionStep n e]), ProofDisjointSet n e)
findWithProofIxUnrestricted
    (UnsafeMkIx x#)
    (UnsafeMkIx y#)
    ds@(UnsafeMkProofDisjointSet _ _ parent# _ dir# labels#) =
        case x# ==# y# of
            1# -> (Ur (Just []), ds)
            _ ->
                runRW# $ \s0 ->
                    case collectUpSteps# parent# dir# labels# x# [] s0 of
                        (# s1, rx#, pathX #) ->
                            case collectUpSteps# parent# dir# labels# y# [] s1 of
                                (# _, ry#, pathY #) ->
                                    case rx# ==# ry# of
                                        1# ->
                                            case stripCommonRootSuffix (reverse pathX) (reverse pathY) of
                                                (remRevX, remRevY) ->
                                                    (Ur (Just (reverse remRevX ++ map flipUnionStep remRevY)), ds)
                                        _ -> (Ur Nothing, ds)
{-# INLINE findWithProofIxUnrestricted #-}

-- | Consume and discard a linear proof-producing disjoint-set handle.
consumeProofDisjointSet :: ProofDisjointSet n e %1 -> Ur ()
consumeProofDisjointSet = unsafeCoerce consumeProofDisjointSetUnrestricted
{-# INLINE consumeProofDisjointSet #-}

consumeProofDisjointSetUnrestricted :: ProofDisjointSet n e -> Ur ()
consumeProofDisjointSetUnrestricted _ = Ur ()
{-# INLINE consumeProofDisjointSetUnrestricted #-}
