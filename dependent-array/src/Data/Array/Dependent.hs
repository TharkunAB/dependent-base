{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Length-indexed immutable arrays ('Array') built on top of linear mutable
arrays with zero runtime bounds checks and zero-copy freezing.
-}
module Data.Array.Dependent (
    -- * Immutable array and verified indices
    Array,
    Ix,
    finToIx,
    ltToIx,
    mkIx,
    ixToInt,

    -- * Construction
    replicateArray,
    tabulateArray,
    tabulateIxArray,
    fromVecArray,

    -- * Indexing and folds
    lengthArray,
    indexArray,
    indexArrayIx,
    indexArrayAt,
    foldlArray,
    toListArray,
    toVecArray,

    -- * Length-preserving and length-indexed transformations
    mapArray,
    zipWithArray,
    reverseArray,
    updateArray,
    appendArray,
    sliceArray,
    takeArray,
    dropArray,
    splitAtArray,
) where

import Data.Array.Dependent.Internal (
    Array (..),
    Ix (..),
    MArray (..),
    allocMArray,
    appendArray,
    dropArray,
    finToIx,
    foldlArray,
    freezeMArray,
    indexArray,
    indexArrayAt,
    indexArrayIx,
    ixToInt,
    lengthArray,
    ltToIx,
    mkIx,
    sliceArray,
    splitAtArray,
    takeArray,
    thawArray,
    toListArray,
    writeMArrayIx,
 )
import Data.Array.Mutable.Linear.Dependent (fillWithIx)
import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))
import GHC.Exts (
    Int#,
    indexArray#,
    newArray#,
    runRW#,
    sizeofArray#,
    unsafeFreezeArray#,
    writeArray#,
    (+#),
    (-#),
    (<#),
 )
import Prelude (error)

-- | Create an immutable array of length @n@ filled with a single element.
replicateArray :: forall a. foreach (n :: Nat) -> a -> Array n a
replicateArray n x = allocMArray n x freezeMArray
{-# INLINE replicateArray #-}

-- | Create an immutable array of length @n@ from a total index generator @Ix n -> a@.
tabulateIxArray :: forall a. foreach (n :: Nat) -> (Ix n -> a) -> Array n a
tabulateIxArray n f =
    allocMArray
        n
        (error "Data.Array.Dependent.tabulateIxArray: uninitialized slot")
        (\marr -> freezeMArray (fillWithIx n f marr))

-- | Create an immutable array of length @n@ from a 'Fin n' generator.
tabulateArray :: forall a. foreach (n :: Nat) -> (Fin n -> a) -> Array n a
tabulateArray n f =
    allocMArray
        n
        (error "Data.Array.Dependent.tabulateArray: uninitialized slot")
        (\marr -> freezeMArray (fillFin n 0# f marr))
  where
    fillFin ::
        forall {k :: Nat}.
        foreach (m :: Nat) ->
        Int# ->
        (Fin m -> a) ->
        MArray k a %1 ->
        MArray k a
    fillFin Zero _ _ marr = marr
    fillFin (Succ m') i# g marr =
        fillFin m' (i# +# 1#) (\j -> g (FS j)) (writeMArrayIx (UnsafeMkIx i#) (g FZ) marr)

-- | Convert a length-indexed vector 'Vec a n' to an 'Array n a' in one linear pass.
fromVecArray :: forall a. foreach (n :: Nat) -> Vec a n -> Array n a
fromVecArray n vec =
    allocMArray
        n
        (error "Data.Array.Dependent.fromVecArray: uninitialized slot")
        (\marr -> freezeMArray (go 0# vec marr))
  where
    go :: forall {k :: Nat} {m :: Nat}. Int# -> Vec a m -> MArray k a %1 -> MArray k a
    go _ VNil marr = marr
    go i# (VCons x xs) marr = go (i# +# 1#) xs (writeMArrayIx (UnsafeMkIx i#) x marr)

-- | Convert an 'Array n a' to a length-indexed vector 'Vec a n'.
toVecArray :: forall a. foreach (n :: Nat) -> Array n a -> Vec a n
toVecArray n (UnsafeMkArray arr#) = go n 0#
  where
    go :: foreach (m :: Nat) -> Int# -> Vec a m
    go Zero _ = VNil
    go (Succ m') i# =
        case indexArray# arr# i# of
            (# x #) -> VCons x (go m' (i# +# 1#))

-- | Map a function over an array while preserving its static length @n@.
mapArray :: forall {n :: Nat} {a} {b}. (a -> b) -> Array n a -> Array n b
mapArray f (UnsafeMkArray src#) =
    runRW#
        ( \s0 ->
            let len# = sizeofArray# src#
             in case newArray# len# (error "Data.Array.Dependent.mapArray: uninitialized slot") s0 of
                    (# s1, dst# #) ->
                        let go i# s =
                                case i# <# len# of
                                    1# -> case indexArray# src# i# of
                                        (# x #) -> case writeArray# dst# i# (f x) s of
                                            s' -> go (i# +# 1#) s'
                                    _ -> case unsafeFreezeArray# dst# s of
                                        (# _, res# #) -> UnsafeMkArray res#
                         in go 0# s1
        )

-- | Combine two equal-length arrays elementwise; length equality is enforced statically.
zipWithArray ::
    forall {n :: Nat} {a} {b} {c}.
    (a -> b -> c) ->
    Array n a ->
    Array n b ->
    Array n c
zipWithArray f (UnsafeMkArray xs#) (UnsafeMkArray ys#) =
    runRW#
        ( \s0 ->
            let len# = sizeofArray# xs#
             in case newArray# len# (error "Data.Array.Dependent.zipWithArray: uninitialized slot") s0 of
                    (# s1, dst# #) ->
                        let go i# s =
                                case i# <# len# of
                                    1# -> case indexArray# xs# i# of
                                        (# x #) -> case indexArray# ys# i# of
                                            (# y #) -> case writeArray# dst# i# (f x y) s of
                                                s' -> go (i# +# 1#) s'
                                    _ -> case unsafeFreezeArray# dst# s of
                                        (# _, res# #) -> UnsafeMkArray res#
                         in go 0# s1
        )

-- | Reverse an array while preserving its static length @n@.
reverseArray :: forall {n :: Nat} {a}. Array n a -> Array n a
reverseArray (UnsafeMkArray src#) =
    runRW#
        ( \s0 ->
            let len# = sizeofArray# src#
             in case newArray# len# (error "Data.Array.Dependent.reverseArray: uninitialized slot") s0 of
                    (# s1, dst# #) ->
                        let go i# s =
                                case i# <# len# of
                                    1# -> case indexArray# src# ((len# -# 1#) -# i#) of
                                        (# x #) -> case writeArray# dst# i# x s of
                                            s' -> go (i# +# 1#) s'
                                    _ -> case unsafeFreezeArray# dst# s of
                                        (# _, res# #) -> UnsafeMkArray res#
                         in go 0# s1
        )

-- | Functional single-slot update of an immutable array via linear 'Data.Array.Mutable.Linear.Dependent.thaw' and zero-copy 'Data.Array.Mutable.Linear.Dependent.freeze'.
updateArray :: forall {n :: Nat} {a}. Fin n -> a -> Array n a -> Array n a
updateArray i val arr =
    thawArray arr (\marr -> freezeMArray (writeMArrayIx (finToIx i) val marr))
{-# INLINE updateArray #-}
