{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Unified linear length-indexed mutable arrays ('LArray' over
@MutableArray#@ and unboxed 'LIntArray' over @MutableByteArray#@) combining
@-XDependentTypes@ compile-time 'Fin'/'Ix' bounds safety with
@dependent-linear@ / @linear-base@ t'Ur' and linear @(,)@, O(1) zero-copy
freezing, and in-place worst-case O(n log n) unboxed heapsort
('sortLIntArray').
-}
module Data.Array.Linear.Dependent (
    -- * Linear mutable array types and indices
    LArray,
    LIntArray,
    Ix,
    finToIx,
    ltToIx,
    ixToInt,

    -- * Boxed linear mutable arrays (MutableArray#)
    withLArray,
    thawLArray,
    sizeLArray,
    readLArray,
    readLArrayIx,
    writeLArray,
    writeLArrayIx,
    modifyLArrayIx,
    swapLArray,
    swapLArrayIx,
    freezeLArray,

    -- * Unboxed Int linear mutable arrays (MutableByteArray#)
    withLIntArray,
    thawLIntArray,
    sizeLIntArray,
    readLIntArray,
    readLIntArrayIx,
    writeLIntArray,
    writeLIntArrayIx,
    modifyLIntArrayIx,
    swapLIntArray,
    swapLIntArrayIx,
    freezeLIntArray,

    -- * In-place zero-allocation unboxed algorithms
    sortLIntArray,
    sortIntArray,
    reverseLIntArray,
    isSortedLIntArray,
) where

import Data.Array.Dependent.Internal (
    Array,
    Ix,
    MArray,
    allocMArray,
    finToIx,
    freezeMArray,
    ixToInt,
    ltToIx,
    modifyMArrayIx,
    readMArray,
    readMArrayIx,
    sizeMArray,
    swapMArrayIx,
    thawArray,
    writeMArray,
    writeMArrayIx,
 )
import Data.Array.Int.Dependent.Internal (
    IntArray,
    MIntArray (..),
    allocMIntArray,
    freezeMIntArray,
    modifyMIntArrayIx,
    readMIntArray,
    readMIntArrayIx,
    sizeMIntArray,
    swapMIntArrayIx,
    thawIntArray,
    writeMIntArray,
    writeMIntArrayIx,
 )
import Data.Fin.Dependent (Fin)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (Nat)
import Foreign.Storable (sizeOf)
import GHC.Exts (
    Int (..),
    Int#,
    MutableByteArray#,
    RealWorld,
    State#,
    getSizeofMutableByteArray#,
    quotInt#,
    readIntArray#,
    runRW#,
    writeIntArray#,
    (*#),
    (+#),
    (-#),
    (<#),
    (<=#),
    (>#),
    (>=#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Bool (..), otherwise, ($))

{- Note [In-place unboxed heapsort on linear LIntArray]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'sortLIntArray' performs a bottom-up Floyd max-heap build followed by
repeated root-to-end extraction directly on the @MutableByteArray#@ backing
@LIntArray n@:

- Worst-case O(n log n) time (immune to quicksort quadratic inputs) and O(1)
  auxiliary space (pure tail-recursive 'siftDown#', zero heap allocations).
- Every element remains an unboxed @Int#@ across @readIntArray#@ and
  @writeIntArray#@, and comparisons use only @>#@ (avoiding subtraction
  overflow on 'minBound'/'maxBound').
- Linear ownership guarantees no aliases exist while mutating in place, and
  the static length index @n :: Nat@ is preserved across the entire sort.
-}

-- | Linearly owned length-indexed mutable boxed array backed by @MutableArray#@.
type LArray = MArray

-- | Linearly owned length-indexed mutable unboxed 'Int' array backed by @MutableByteArray#@.
type LIntArray = MIntArray

-- | Allocate an initialised linear 'LArray' of static length @n@ for a linear scope.
withLArray ::
    forall a b.
    foreach (n :: Nat) ->
    a ->
    (LArray n a %1 -> Ur b) %1 ->
    b
withLArray = allocMArray
{-# INLINE withLArray #-}

-- | Copy an immutable 'Array' into a fresh linearly owned 'LArray'.
thawLArray ::
    forall {n :: Nat} {a} {b}.
    Array n a ->
    (LArray n a %1 -> Ur b) %1 ->
    b
thawLArray = thawArray
{-# INLINE thawLArray #-}

-- | Read the length of a linear 'LArray' in O(1).
sizeLArray :: forall {n :: Nat} {a}. LArray n a %1 -> (Ur Int, LArray n a)
sizeLArray = sizeMArray
{-# INLINE sizeLArray #-}

-- | Read slot @i :: Fin n@ of a linear 'LArray' with zero runtime bounds checks.
readLArray :: forall {n :: Nat} {a}. Fin n -> LArray n a %1 -> (Ur a, LArray n a)
readLArray = readMArray
{-# INLINE readLArray #-}

-- | Read slot @i :: Ix n@ of a linear 'LArray' with zero runtime bounds checks.
readLArrayIx :: forall {n :: Nat} {a}. Ix n -> LArray n a %1 -> (Ur a, LArray n a)
readLArrayIx = readMArrayIx
{-# INLINE readLArrayIx #-}

-- | Write slot @i :: Fin n@ of a linear 'LArray' in place with zero bounds checks.
writeLArray :: forall {n :: Nat} {a}. Fin n -> a -> LArray n a %1 -> LArray n a
writeLArray = writeMArray
{-# INLINE writeLArray #-}

-- | Write slot @i :: Ix n@ of a linear 'LArray' in place with zero bounds checks.
writeLArrayIx :: forall {n :: Nat} {a}. Ix n -> a -> LArray n a %1 -> LArray n a
writeLArrayIx = writeMArrayIx
{-# INLINE writeLArrayIx #-}

-- | Update slot @i :: Ix n@ of a linear 'LArray' in place with a pure function.
modifyLArrayIx :: forall {n :: Nat} {a}. Ix n -> (a -> a) -> LArray n a %1 -> LArray n a
modifyLArrayIx = modifyMArrayIx
{-# INLINE modifyLArrayIx #-}

-- | Swap two slots addressed by 'Fin' in place inside a linear 'LArray'.
swapLArray :: forall {n :: Nat} {a}. Fin n -> Fin n -> LArray n a %1 -> LArray n a
swapLArray i j = swapMArrayIx (finToIx i) (finToIx j)
{-# INLINE swapLArray #-}

-- | Swap two slots addressed by 'Ix' in place inside a linear 'LArray'.
swapLArrayIx :: forall {n :: Nat} {a}. Ix n -> Ix n -> LArray n a %1 -> LArray n a
swapLArrayIx = swapMArrayIx
{-# INLINE swapLArrayIx #-}

-- | Zero-copy O(1) freeze: consumes a linear 'LArray' and returns an immutable 'Array'.
freezeLArray :: forall {n :: Nat} {a}. LArray n a %1 -> Ur (Array n a)
freezeLArray = freezeMArray
{-# INLINE freezeLArray #-}

-- | Allocate an initialised linear unboxed 'LIntArray' of static length @n@.
withLIntArray ::
    forall b.
    foreach (n :: Nat) ->
    Int ->
    (LIntArray n %1 -> Ur b) %1 ->
    b
withLIntArray = allocMIntArray
{-# INLINE withLIntArray #-}

-- | Copy an immutable 'IntArray' into a fresh linearly owned 'LIntArray'.
thawLIntArray ::
    forall {n :: Nat} {b}.
    IntArray n ->
    (LIntArray n %1 -> Ur b) %1 ->
    b
thawLIntArray = thawIntArray
{-# INLINE thawLIntArray #-}

-- | Read the element count of a linear 'LIntArray' in O(1).
sizeLIntArray :: forall {n :: Nat}. LIntArray n %1 -> (Ur Int, LIntArray n)
sizeLIntArray = sizeMIntArray
{-# INLINE sizeLIntArray #-}

-- | Read slot @i :: Fin n@ of a linear 'LIntArray' with zero bounds checks.
readLIntArray :: forall {n :: Nat}. Fin n -> LIntArray n %1 -> (Ur Int, LIntArray n)
readLIntArray = readMIntArray
{-# INLINE readLIntArray #-}

-- | Read slot @i :: Ix n@ of a linear 'LIntArray' with zero bounds checks.
readLIntArrayIx :: forall {n :: Nat}. Ix n -> LIntArray n %1 -> (Ur Int, LIntArray n)
readLIntArrayIx = readMIntArrayIx
{-# INLINE readLIntArrayIx #-}

-- | Write slot @i :: Fin n@ of a linear 'LIntArray' in place with zero bounds checks.
writeLIntArray :: forall {n :: Nat}. Fin n -> Int -> LIntArray n %1 -> LIntArray n
writeLIntArray = writeMIntArray
{-# INLINE writeLIntArray #-}

-- | Write slot @i :: Ix n@ of a linear 'LIntArray' in place with zero bounds checks.
writeLIntArrayIx :: forall {n :: Nat}. Ix n -> Int -> LIntArray n %1 -> LIntArray n
writeLIntArrayIx = writeMIntArrayIx
{-# INLINE writeLIntArrayIx #-}

-- | Update slot @i :: Ix n@ of a linear 'LIntArray' in place with a pure function.
modifyLIntArrayIx :: forall {n :: Nat}. Ix n -> (Int -> Int) -> LIntArray n %1 -> LIntArray n
modifyLIntArrayIx = modifyMIntArrayIx
{-# INLINE modifyLIntArrayIx #-}

-- | Swap two slots addressed by 'Fin' in place inside a linear 'LIntArray'.
swapLIntArray :: forall {n :: Nat}. Fin n -> Fin n -> LIntArray n %1 -> LIntArray n
swapLIntArray i j = swapMIntArrayIx (finToIx i) (finToIx j)
{-# INLINE swapLIntArray #-}

-- | Swap two slots addressed by 'Ix' in place inside a linear 'LIntArray'.
swapLIntArrayIx :: forall {n :: Nat}. Ix n -> Ix n -> LIntArray n %1 -> LIntArray n
swapLIntArrayIx = swapMIntArrayIx
{-# INLINE swapLIntArrayIx #-}

-- | Zero-copy O(1) freeze: consumes a linear 'LIntArray' and returns an immutable 'IntArray'.
freezeLIntArray :: forall {n :: Nat}. LIntArray n %1 -> Ur (IntArray n)
freezeLIntArray = freezeMIntArray
{-# INLINE freezeLIntArray #-}

bytesToIntCount# :: Int# -> Int#
bytesToIntCount# bytes# = case sizeOf (0 :: Int) of
    I# sz# -> bytes# `quotInt#` sz#
{-# INLINE bytesToIntCount# #-}

siftDown# :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
siftDown# mba# root# end# s0 =
    let left# = (root# *# 2#) +# 1#
     in case left# >=# end# of
            1# -> s0
            _ ->
                case readIntArray# mba# root# s0 of
                    (# s1, rootVal# #) ->
                        case readIntArray# mba# left# s1 of
                            (# s2, leftVal# #) ->
                                let right# = left# +# 1#
                                 in case right# <# end# of
                                        1# ->
                                            case readIntArray# mba# right# s2 of
                                                (# s3, rightVal# #) ->
                                                    chooseAndSift# s3 rootVal# left# leftVal# right# rightVal#
                                        _ ->
                                            case leftVal# ># rootVal# of
                                                1# -> swapAndRecurse# s2 rootVal# left# leftVal#
                                                _ -> s2
  where
    swapAndRecurse# :: State# RealWorld -> Int# -> Int# -> Int# -> State# RealWorld
    swapAndRecurse# s rootVal# child# childVal# =
        case writeIntArray# mba# root# childVal# s of
            s' -> case writeIntArray# mba# child# rootVal# s' of
                s'' -> siftDown# mba# child# end# s''

    chooseAndSift# :: State# RealWorld -> Int# -> Int# -> Int# -> Int# -> Int# -> State# RealWorld
    chooseAndSift# s rootVal# left# leftVal# right# rightVal#
        | 1# <- leftVal# ># rootVal#
        , 1# <- leftVal# >=# rightVal# =
            swapAndRecurse# s rootVal# left# leftVal#
        | 1# <- rightVal# ># rootVal# =
            swapAndRecurse# s rootVal# right# rightVal#
        | otherwise = s

buildMaxHeap# :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
buildMaxHeap# mba# len# i# s
    | 1# <- i# <# 0# = s
    | otherwise =
        case siftDown# mba# i# len# s of
            s' -> buildMaxHeap# mba# len# (i# -# 1#) s'

extractSorted# :: MutableByteArray# RealWorld -> Int# -> State# RealWorld -> State# RealWorld
extractSorted# mba# end# s0
    | 1# <- end# <=# 0# = s0
    | otherwise =
        case readIntArray# mba# 0# s0 of
            (# s1, maxVal# #) ->
                case readIntArray# mba# end# s1 of
                    (# s2, lastVal# #) ->
                        case writeIntArray# mba# 0# lastVal# s2 of
                            s3 -> case writeIntArray# mba# end# maxVal# s3 of
                                s4 -> case siftDown# mba# 0# end# s4 of
                                    s5 -> extractSorted# mba# (end# -# 1#) s5

{- | Sort a linear unboxed 'LIntArray' in ascending order in place using
worst-case O(n log n), O(1)-space binary heapsort with zero heap allocations
and zero runtime bounds checks, preserving the static length @n :: Nat@.
-}
sortLIntArray :: forall {n :: Nat}. LIntArray n %1 -> LIntArray n
sortLIntArray = unsafeCoerce sortLIntArrayUnrestricted
{-# INLINE sortLIntArray #-}

sortLIntArrayUnrestricted :: forall {n :: Nat}. LIntArray n -> LIntArray n
sortLIntArrayUnrestricted arr@(UnsafeMkMIntArray mba#) =
    runRW# $ \s0 ->
        case getSizeofMutableByteArray# mba# s0 of
            (# s1, bytes# #) ->
                let len# = bytesToIntCount# bytes#
                 in case len# <=# 1# of
                        1# -> arr
                        _ ->
                            let start# = (len# -# 2#) `quotInt#` 2#
                             in case buildMaxHeap# mba# len# start# s1 of
                                    s2 -> case extractSorted# mba# (len# -# 1#) s2 of
                                        _ -> arr

{- | Pure length-preserving ascending sort of an immutable 'IntArray' via
'thawLIntArray', in-place 'sortLIntArray', and zero-copy 'freezeLIntArray'.
-}
sortIntArray :: forall {n :: Nat}. IntArray n -> IntArray n
sortIntArray arr = thawLIntArray arr (\marr -> freezeLIntArray (sortLIntArray marr))
{-# INLINE sortIntArray #-}

reverseInPlaceLoop# :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
reverseInPlaceLoop# mba# lo# hi# s0
    | 1# <- lo# >=# hi# = s0
    | otherwise =
        case readIntArray# mba# lo# s0 of
            (# s1, a# #) ->
                case readIntArray# mba# hi# s1 of
                    (# s2, b# #) ->
                        case writeIntArray# mba# lo# b# s2 of
                            s3 -> case writeIntArray# mba# hi# a# s3 of
                                s4 -> reverseInPlaceLoop# mba# (lo# +# 1#) (hi# -# 1#) s4

-- | Reverse a linear unboxed 'LIntArray' in place in O(n) with zero allocations.
reverseLIntArray :: forall {n :: Nat}. LIntArray n %1 -> LIntArray n
reverseLIntArray = unsafeCoerce reverseLIntArrayUnrestricted
{-# INLINE reverseLIntArray #-}

reverseLIntArrayUnrestricted :: forall {n :: Nat}. LIntArray n -> LIntArray n
reverseLIntArrayUnrestricted arr@(UnsafeMkMIntArray mba#) =
    runRW# $ \s0 ->
        case getSizeofMutableByteArray# mba# s0 of
            (# s1, bytes# #) ->
                let len# = bytesToIntCount# bytes#
                 in case reverseInPlaceLoop# mba# 0# (len# -# 1#) s1 of
                        _ -> arr

isSortedLoop# :: MutableByteArray# RealWorld -> Int# -> Int# -> Int# -> State# RealWorld -> (# State# RealWorld, Bool #)
isSortedLoop# mba# len# i# prev# s0
    | 1# <- i# >=# len# = (# s0, True #)
    | otherwise =
        case readIntArray# mba# i# s0 of
            (# s1, cur# #) ->
                case prev# ># cur# of
                    1# -> (# s1, False #)
                    _ -> isSortedLoop# mba# len# (i# +# 1#) cur# s1

-- | Check in O(n) whether a linear 'LIntArray' is sorted in non-decreasing order.
isSortedLIntArray :: forall {n :: Nat}. LIntArray n %1 -> (Ur Bool, LIntArray n)
isSortedLIntArray = unsafeCoerce isSortedLIntArrayUnrestricted
{-# INLINE isSortedLIntArray #-}

isSortedLIntArrayUnrestricted :: forall {n :: Nat}. LIntArray n -> (Ur Bool, LIntArray n)
isSortedLIntArrayUnrestricted arr@(UnsafeMkMIntArray mba#) =
    runRW# $ \s0 ->
        case getSizeofMutableByteArray# mba# s0 of
            (# s1, bytes# #) ->
                let len# = bytesToIntCount# bytes#
                 in case len# <=# 1# of
                        1# -> (Ur True, arr)
                        _ ->
                            case readIntArray# mba# 0# s1 of
                                (# s2, first# #) ->
                                    case isSortedLoop# mba# len# 1# first# s2 of
                                        (# _, ok #) -> (Ur ok, arr)
