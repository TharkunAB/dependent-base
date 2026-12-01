{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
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
) where

import Data.Array.Dependent.Internal (Ix (..), finToIx, natToInt#)
import Data.Array.Int.Dependent.Internal (IntArray (..))
import Data.Fin.Dependent (Fin)
import Data.Linear.Dependent (LPair (..), Ur (..))
import Data.Nat.Dependent (Nat)
import Foreign.Storable (sizeOf)
import GHC.Exts (
    Int (..),
    Int#,
    MutableByteArray#,
    RealWorld,
    State#,
    newByteArray#,
    readIntArray#,
    runRW#,
    unsafeFreezeByteArray#,
    writeIntArray#,
    (*#),
    (+#),
    (-#),
    (<#),
    (==#),
    (>#),
    (>=#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Bool (..), Maybe (..), otherwise, ($))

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
mkDisjointIx :: Int -> DisjointSet n %1 -> LPair (Ur (Maybe (Ix n))) (DisjointSet n)
mkDisjointIx i = unsafeCoerce (mkDisjointIxUnrestricted i)
{-# INLINE mkDisjointIx #-}

mkDisjointIxUnrestricted :: Int -> DisjointSet n -> LPair (Ur (Maybe (Ix n))) (DisjointSet n)
mkDisjointIxUnrestricted (I# i#) ds@(UnsafeMkDisjointSet n# _ _ _) =
    case i# >=# 0# of
        1# -> case i# <# n# of
            1# -> LPair (Ur (Just (UnsafeMkIx i#))) ds
            _ -> LPair (Ur Nothing) ds
        _ -> LPair (Ur Nothing) ds
{-# INLINE mkDisjointIxUnrestricted #-}

-- | Read the total number of elements @n@ in O(1).
sizeDisjointSet :: DisjointSet n %1 -> LPair (Ur Int) (DisjointSet n)
sizeDisjointSet = unsafeCoerce sizeDisjointSetUnrestricted
{-# INLINE sizeDisjointSet #-}

sizeDisjointSetUnrestricted :: DisjointSet n -> LPair (Ur Int) (DisjointSet n)
sizeDisjointSetUnrestricted ds@(UnsafeMkDisjointSet n# _ _ _) = LPair (Ur (I# n#)) ds
{-# INLINE sizeDisjointSetUnrestricted #-}

-- | Read the current number of disjoint connected components in O(1).
numComponents :: DisjointSet n %1 -> LPair (Ur Int) (DisjointSet n)
numComponents = unsafeCoerce numComponentsUnrestricted
{-# INLINE numComponents #-}

numComponentsUnrestricted :: DisjointSet n -> LPair (Ur Int) (DisjointSet n)
numComponentsUnrestricted ds@(UnsafeMkDisjointSet _ comps# _ _) = LPair (Ur (I# comps#)) ds
{-# INLINE numComponentsUnrestricted #-}

-- | Find the canonical representative of a verified index with path halving.
findIx :: Ix n -> DisjointSet n %1 -> LPair (Ur (Ix n)) (DisjointSet n)
findIx i = unsafeCoerce (findIxUnrestricted i)
{-# INLINE findIx #-}

findIxUnrestricted :: Ix n -> DisjointSet n -> LPair (Ur (Ix n)) (DisjointSet n)
findIxUnrestricted (UnsafeMkIx x#) ds@(UnsafeMkDisjointSet _ _ parent# _) =
    runRW# $ \s0 ->
        case findRootLoop# parent# x# s0 of
            (# _, root# #) -> LPair (Ur (UnsafeMkIx root#)) ds
{-# INLINE findIxUnrestricted #-}

-- | Find the canonical representative of a 'Fin' index with path halving.
findFin :: Fin n -> DisjointSet n %1 -> LPair (Ur (Ix n)) (DisjointSet n)
findFin i = findIx (finToIx i)
{-# INLINE findFin #-}

-- | Check whether two verified indices belong to the same connected component.
sameSetIx :: Ix n -> Ix n -> DisjointSet n %1 -> LPair (Ur Bool) (DisjointSet n)
sameSetIx i j = unsafeCoerce (sameSetIxUnrestricted i j)
{-# INLINE sameSetIx #-}

sameSetIxUnrestricted :: Ix n -> Ix n -> DisjointSet n -> LPair (Ur Bool) (DisjointSet n)
sameSetIxUnrestricted (UnsafeMkIx x#) (UnsafeMkIx y#) ds@(UnsafeMkDisjointSet _ _ parent# _) =
    runRW# $ \s0 ->
        case findRootLoop# parent# x# s0 of
            (# s1, rx# #) ->
                case findRootLoop# parent# y# s1 of
                    (# _, ry# #) ->
                        case rx# ==# ry# of
                            1# -> LPair (Ur True) ds
                            _ -> LPair (Ur False) ds
{-# INLINE sameSetIxUnrestricted #-}

-- | Check whether two 'Fin' indices belong to the same connected component.
sameSetFin :: Fin n -> Fin n -> DisjointSet n %1 -> LPair (Ur Bool) (DisjointSet n)
sameSetFin i j = sameSetIx (finToIx i) (finToIx j)
{-# INLINE sameSetFin #-}

{- | Merge the components of two verified indices using union-by-rank.
Returns 'True' when two distinct components were merged and 'False' when
both indices were already in the same component.
-}
unionIx :: Ix n -> Ix n -> DisjointSet n %1 -> LPair (Ur Bool) (DisjointSet n)
unionIx i j = unsafeCoerce (unionIxUnrestricted i j)
{-# INLINE unionIx #-}

unionIxUnrestricted :: Ix n -> Ix n -> DisjointSet n -> LPair (Ur Bool) (DisjointSet n)
unionIxUnrestricted (UnsafeMkIx x#) (UnsafeMkIx y#) ds@(UnsafeMkDisjointSet n# comps# parent# rank#) =
    runRW# $ \s0 ->
        case findRootLoop# parent# x# s0 of
            (# s1, rx# #) ->
                case findRootLoop# parent# y# s1 of
                    (# s2, ry# #) ->
                        case rx# ==# ry# of
                            1# -> LPair (Ur False) ds
                            _ ->
                                case readIntArray# rank# rx# s2 of
                                    (# s3, rkx# #) ->
                                        case readIntArray# rank# ry# s3 of
                                            (# s4, rky# #) ->
                                                case rkx# <# rky# of
                                                    1# ->
                                                        case writeIntArray# parent# rx# ry# s4 of
                                                            _ -> LPair (Ur True) (UnsafeMkDisjointSet n# (comps# -# 1#) parent# rank#)
                                                    _ ->
                                                        case rkx# ># rky# of
                                                            1# ->
                                                                case writeIntArray# parent# ry# rx# s4 of
                                                                    _ -> LPair (Ur True) (UnsafeMkDisjointSet n# (comps# -# 1#) parent# rank#)
                                                            _ ->
                                                                case writeIntArray# parent# ry# rx# s4 of
                                                                    s5 -> case writeIntArray# rank# rx# (rkx# +# 1#) s5 of
                                                                        _ -> LPair (Ur True) (UnsafeMkDisjointSet n# (comps# -# 1#) parent# rank#)
{-# INLINE unionIxUnrestricted #-}

-- | Merge the components of two 'Fin' indices using union-by-rank.
unionFin :: Fin n -> Fin n -> DisjointSet n %1 -> LPair (Ur Bool) (DisjointSet n)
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
