{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Trusted primop core for length-indexed unboxed 'Int' arrays ('IntArray')
and linear mutable unboxed 'Int' arrays ('MIntArray') backed by 'ByteArray#'
and 'MutableByteArray#', with zero runtime bounds checks and zero-copy safe
freezing via 'unsafeFreezeByteArray#'.
-}
module Data.Array.Int.Dependent.Internal (
    -- * Length-indexed unboxed Int array types
    IntArray (..),
    MIntArray (..),
    mkIntIx,
    lengthIntArray,

    -- * Immutable unboxed Int array primitives
    indexIntArrayIx,
    indexIntArray,
    indexIntArrayAt,
    foldlIntArray,
    sumIntArray,
    toListIntArray,

    -- * Linear mutable unboxed Int array primitives
    allocMIntArray,
    thawIntArray,
    sizeMIntArray,
    readMIntArrayIx,
    readMIntArray,
    writeMIntArrayIx,
    writeMIntArray,
    modifyMIntArrayIx,
    swapMIntArrayIx,
    freezeMIntArray,

    -- * Single-pass internal builders
    fillMIntArrayWithIx,
    mapIntArrayPrim,
    zipWithIntArrayPrim,
    reverseIntArrayPrim,
    appendIntArray,
    sliceIntArray,
    takeIntArray,
    dropIntArray,
    splitAtIntArray,
) where

import Data.Array.Dependent.Internal (Ix (..), finToIx, ltToIx, natToInt#)
import Data.Fin.Dependent (Fin)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (LE, LTNat, Nat, plus)
import Foreign.Storable (sizeOf)
import GHC.Exts (
    ByteArray#,
    Int (..),
    Int#,
    MutableByteArray#,
    RealWorld,
    State#,
    copyByteArray#,
    getSizeofMutableByteArray#,
    indexIntArray#,
    newByteArray#,
    quotInt#,
    readIntArray#,
    runRW#,
    sizeofByteArray#,
    unsafeFreezeByteArray#,
    writeIntArray#,
    (*#),
    (+#),
    (-#),
    (<#),
    (>=#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Maybe (..))

{- Note [Trusted linear-dependent unboxed ByteArray boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This internal module connects GHC's unboxed 'ByteArray#' and
'MutableByteArray#' primops to Dependent Haskell length indices and Linear
Haskell unique ownership:

1. Byte-length invariant: every @IntArray n@ wraps a @ByteArray#@ whose
   @sizeofByteArray#@ equals @natToInt# n *# intSizeBytes#@, and every
   @MIntArray n@ wraps a @MutableByteArray# RealWorld@ of the same byte size.
2. Index invariant: every @Ix n@ satisfies @0# <=# i# <# natToInt# n@, so all
   @indexIntArray#@, @readIntArray#@, and @writeIntArray#@ calls omit runtime
   bounds checks safely and operate directly on unboxed @Int#@ values without
   heap boxing.
3. Initialisation and zero-copy freeze: 'allocMIntArray' writes every slot with
   the supplied initial 'Int' before exposing the linear handle 'MIntArray n',
   so callers can never observe uninitialised bytes. 'freezeMIntArray' consumes
   the unique linear handle and calls 'unsafeFreezeByteArray#' with zero copy.
-}

-- | Immutable unboxed 'Int' array whose static length is @n :: Nat@.
type role IntArray nominal
data IntArray (n :: Nat) = UnsafeMkIntArray ByteArray#

-- | Linearly owned mutable unboxed 'Int' array whose static length is @n :: Nat@.
type role MIntArray nominal
data MIntArray (n :: Nat) where
    UnsafeMkMIntArray :: MutableByteArray# RealWorld -> MIntArray n

-- | Convert an element count to a byte count.
intBytes# :: Int# -> Int#
intBytes# n# = case sizeOf (0 :: Int) of
    I# sz# -> n# *# sz#
{-# INLINE intBytes# #-}

-- | Convert a byte count to an 'Int' element count.
bytesToInts# :: Int# -> Int#
bytesToInts# bytes# = case sizeOf (0 :: Int) of
    I# sz# -> bytes# `quotInt#` sz#
{-# INLINE bytesToInts# #-}

-- | Linear wrapper around GHC's 'runRW#' for trusted primop sequencing.
unsafeRunRWLinear :: forall o. (State# RealWorld -> o) %1 -> o
unsafeRunRWLinear = unsafeCoerce (runRW# @_ @o)
{-# INLINE unsafeRunRWLinear #-}

-- | Element count of an immutable 'IntArray n' as an unboxed 'Int#'.
lengthIntArray# :: ByteArray# -> Int#
lengthIntArray# ba# = bytesToInts# (sizeofByteArray# ba#)
{-# INLINE lengthIntArray# #-}

-- | Read the length of an immutable unboxed 'IntArray' in O(1).
lengthIntArray :: forall {n :: Nat}. IntArray n -> Int
lengthIntArray (UnsafeMkIntArray ba#) = I# (lengthIntArray# ba#)
{-# INLINE lengthIntArray #-}

-- | Check a runtime 'Int' once against an 'IntArray' length to obtain an 'Ix n'.
mkIntIx :: forall {n :: Nat}. Int -> IntArray n -> Maybe (Ix n)
mkIntIx (I# i#) (UnsafeMkIntArray ba#) =
    case (i# >=# 0#) of
        1# -> case (i# <# lengthIntArray# ba#) of
            1# -> Just (UnsafeMkIx i#)
            _ -> Nothing
        _ -> Nothing
{-# INLINE mkIntIx #-}

-- | Index an immutable 'IntArray' with a verified machine index 'Ix n' (zero bounds check).
indexIntArrayIx :: forall {n :: Nat}. Ix n -> IntArray n -> Int
indexIntArrayIx (UnsafeMkIx i#) (UnsafeMkIntArray ba#) =
    I# (indexIntArray# ba# i#)
{-# INLINE indexIntArrayIx #-}

-- | Total bounds-checked indexing of an immutable 'IntArray' using 'Fin n'.
indexIntArray :: forall {n :: Nat}. Fin n -> IntArray n -> Int
indexIntArray i arr = indexIntArrayIx (finToIx i) arr
{-# INLINE indexIntArray #-}

-- | Total bounds-checked indexing of an immutable 'IntArray' using @LTNat i n@.
indexIntArrayAt :: forall {n :: Nat}. foreach (i :: Nat) -> LTNat i n -> IntArray n -> Int
indexIntArrayAt i pf arr = indexIntArrayIx (ltToIx i pf) arr
{-# INLINE indexIntArrayAt #-}

-- | Strict left fold over an immutable 'IntArray' using an unboxed 'Int#' loop.
foldlIntArray :: forall {n :: Nat} {b}. (b -> Int -> b) -> b -> IntArray n -> b
foldlIntArray f z0 (UnsafeMkIntArray ba#) = go 0# z0
  where
    len# = lengthIntArray# ba#
    go i# !acc =
        case i# <# len# of
            1# -> go (i# +# 1#) (f acc (I# (indexIntArray# ba# i#)))
            _ -> acc
{-# INLINE foldlIntArray #-}

-- | Sum every element of an immutable 'IntArray' in a tight unboxed 'Int#' loop.
sumIntArray :: forall {n :: Nat}. IntArray n -> Int
sumIntArray (UnsafeMkIntArray ba#) = I# (go 0# 0#)
  where
    len# = lengthIntArray# ba#
    go i# acc# =
        case i# <# len# of
            1# -> go (i# +# 1#) (acc# +# indexIntArray# ba# i#)
            _ -> acc#
{-# INLINE sumIntArray #-}

-- | Convert an immutable 'IntArray' to a list in index order.
toListIntArray :: forall {n :: Nat}. IntArray n -> [Int]
toListIntArray (UnsafeMkIntArray ba#) = go 0#
  where
    len# = lengthIntArray# ba#
    go i# =
        case i# <# len# of
            1# -> I# (indexIntArray# ba# i#) : go (i# +# 1#)
            _ -> []
{-# INLINE toListIntArray #-}

-- | Internal unboxed fill loop writing @val#@ into indices @0 .. len# - 1@.
fillInitLoop# :: MutableByteArray# RealWorld -> Int# -> Int# -> Int# -> State# RealWorld -> State# RealWorld
fillInitLoop# mba# i# len# val# s =
    case i# <# len# of
        1# -> fillInitLoop# mba# (i# +# 1#) len# val# (writeIntArray# mba# i# val# s)
        _ -> s

-- | Allocate an initialised linear mutable unboxed 'Int' array of static length @n@.
allocMIntArray ::
    forall b.
    foreach (n :: Nat) ->
    Int ->
    (MIntArray n %1 -> Ur b) %1 ->
    b
allocMIntArray n (I# init#) k =
    let !len# = natToInt# n
     in case unsafeRunRWLinear
            ( \s0 -> case newByteArray# (intBytes# len#) s0 of
                (# s1, mba# #) -> case fillInitLoop# mba# 0# len# init# s1 of
                    _ -> k (UnsafeMkMIntArray mba#)
            ) of
            Ur res -> res
{-# INLINE allocMIntArray #-}

-- | Copy an immutable 'IntArray n' into a fresh linear mutable 'MIntArray n'.
thawIntArray ::
    forall {n :: Nat} {b}.
    IntArray n ->
    (MIntArray n %1 -> Ur b) %1 ->
    b
thawIntArray (UnsafeMkIntArray ba#) k =
    let !bytes# = sizeofByteArray# ba#
     in case unsafeRunRWLinear
            ( \s0 -> case newByteArray# bytes# s0 of
                (# s1, mba# #) -> case copyByteArray# ba# 0# mba# 0# bytes# s1 of
                    _ -> k (UnsafeMkMIntArray mba#)
            ) of
            Ur res -> res
{-# INLINE thawIntArray #-}

-- | Query the length of a linear mutable unboxed 'Int' array in O(1).
sizeMIntArray :: forall {n :: Nat}. MIntArray n %1 -> (Ur Int, MIntArray n)
sizeMIntArray (UnsafeMkMIntArray mba#) =
    unsafeRunRWLinear
        ( \s -> case getSizeofMutableByteArray# mba# s of
            (# _, bytes# #) -> (Ur (I# (bytesToInts# bytes#)), UnsafeMkMIntArray mba#)
        )
{-# INLINE sizeMIntArray #-}

-- | Read slot @i :: Ix n@ of a linear mutable 'MIntArray' with zero bounds checks.
readMIntArrayIx :: forall {n :: Nat}. Ix n -> MIntArray n %1 -> (Ur Int, MIntArray n)
readMIntArrayIx (UnsafeMkIx i#) (UnsafeMkMIntArray mba#) =
    unsafeRunRWLinear
        ( \s -> case readIntArray# mba# i# s of
            (# _, x# #) -> (Ur (I# x#), UnsafeMkMIntArray mba#)
        )
{-# INLINE readMIntArrayIx #-}

-- | Read slot @i :: Fin n@ of a linear mutable 'MIntArray' with zero bounds checks.
readMIntArray :: forall {n :: Nat}. Fin n -> MIntArray n %1 -> (Ur Int, MIntArray n)
readMIntArray i marr = readMIntArrayIx (finToIx i) marr
{-# INLINE readMIntArray #-}

-- | Write slot @i :: Ix n@ of a linear mutable 'MIntArray' in place with zero bounds checks.
writeMIntArrayIx :: forall {n :: Nat}. Ix n -> Int -> MIntArray n %1 -> MIntArray n
writeMIntArrayIx (UnsafeMkIx i#) (I# x#) (UnsafeMkMIntArray mba#) =
    unsafeRunRWLinear
        ( \s -> case writeIntArray# mba# i# x# s of
            _ -> UnsafeMkMIntArray mba#
        )
{-# INLINE writeMIntArrayIx #-}

-- | Write slot @i :: Fin n@ of a linear mutable 'MIntArray' in place with zero bounds checks.
writeMIntArray :: forall {n :: Nat}. Fin n -> Int -> MIntArray n %1 -> MIntArray n
writeMIntArray i x marr = writeMIntArrayIx (finToIx i) x marr
{-# INLINE writeMIntArray #-}

-- | Apply a pure function in place to slot @i :: Ix n@ of a linear mutable 'MIntArray'.
modifyMIntArrayIx :: forall {n :: Nat}. Ix n -> (Int -> Int) -> MIntArray n %1 -> MIntArray n
modifyMIntArrayIx i f marr =
    case readMIntArrayIx i marr of
        (Ur x, marr') -> writeMIntArrayIx i (f x) marr'
{-# INLINE modifyMIntArrayIx #-}

-- | Swap slots @i@ and @j@ in place inside a linear mutable 'MIntArray' with zero bounds checks.
swapMIntArrayIx :: forall {n :: Nat}. Ix n -> Ix n -> MIntArray n %1 -> MIntArray n
swapMIntArrayIx i j marr =
    case readMIntArrayIx i marr of
        (Ur xi, marr1) ->
            case readMIntArrayIx j marr1 of
                (Ur xj, marr2) ->
                    writeMIntArrayIx j xi (writeMIntArrayIx i xj marr2)
{-# INLINE swapMIntArrayIx #-}

{- | Consume a linearly owned mutable 'MIntArray n' and freeze it in O(1) without
copying bytes, producing an immutable 'IntArray n'.
-}
freezeMIntArray :: forall {n :: Nat}. MIntArray n %1 -> Ur (IntArray n)
freezeMIntArray (UnsafeMkMIntArray mba#) =
    unsafeRunRWLinear
        ( \s -> case unsafeFreezeByteArray# mba# s of
            (# _, ba# #) -> Ur (UnsafeMkIntArray ba#)
        )
{-# INLINE freezeMIntArray #-}

-- | Fill every slot @0 .. n-1@ of a linear mutable 'MIntArray' using an index generator.
fillMIntArrayWithIx ::
    foreach (n :: Nat) ->
    (Ix n -> Int) ->
    MIntArray n %1 ->
    MIntArray n
fillMIntArrayWithIx n f = go 0#
  where
    len# :: Int#
    len# = natToInt# n
    go :: Int# -> MIntArray n %1 -> MIntArray n
    go i# marr =
        case i# <# len# of
            1# -> go (i# +# 1#) (writeMIntArrayIx (UnsafeMkIx i#) (f (UnsafeMkIx i#)) marr)
            _ -> marr

-- | Single-pass unboxed map preserving static length @n@.
mapIntArrayPrim :: forall {n :: Nat}. (Int -> Int) -> IntArray n -> IntArray n
mapIntArrayPrim f (UnsafeMkIntArray ba#) =
    let !len# = lengthIntArray# ba#
     in runRW#
            ( \s0 -> case newByteArray# (intBytes# len#) s0 of
                (# s1, mba# #) ->
                    let go i# s =
                            case i# <# len# of
                                1# -> case f (I# (indexIntArray# ba# i#)) of
                                    I# y# -> go (i# +# 1#) (writeIntArray# mba# i# y# s)
                                _ -> case unsafeFreezeByteArray# mba# s of
                                    (# _, ba'# #) -> UnsafeMkIntArray ba'#
                     in go 0# s1
            )

-- | Single-pass unboxed zipWith on two equal-length 'IntArray's.
zipWithIntArrayPrim :: forall {n :: Nat}. (Int -> Int -> Int) -> IntArray n -> IntArray n -> IntArray n
zipWithIntArrayPrim f (UnsafeMkIntArray ba1#) (UnsafeMkIntArray ba2#) =
    let !len# = lengthIntArray# ba1#
     in runRW#
            ( \s0 -> case newByteArray# (intBytes# len#) s0 of
                (# s1, mba# #) ->
                    let go i# s =
                            case i# <# len# of
                                1# -> case f (I# (indexIntArray# ba1# i#)) (I# (indexIntArray# ba2# i#)) of
                                    I# z# -> go (i# +# 1#) (writeIntArray# mba# i# z# s)
                                _ -> case unsafeFreezeByteArray# mba# s of
                                    (# _, ba'# #) -> UnsafeMkIntArray ba'#
                     in go 0# s1
            )

-- | Single-pass unboxed reverse preserving static length @n@.
reverseIntArrayPrim :: forall {n :: Nat}. IntArray n -> IntArray n
reverseIntArrayPrim (UnsafeMkIntArray ba#) =
    let !len# = lengthIntArray# ba#
     in runRW#
            ( \s0 -> case newByteArray# (intBytes# len#) s0 of
                (# s1, mba# #) ->
                    let go i# s =
                            case i# <# len# of
                                1# ->
                                    let x# = indexIntArray# ba# ((len# -# 1#) -# i#)
                                     in go (i# +# 1#) (writeIntArray# mba# i# x# s)
                                _ -> case unsafeFreezeByteArray# mba# s of
                                    (# _, ba'# #) -> UnsafeMkIntArray ba'#
                     in go 0# s1
            )

{- | Concatenate two length-indexed unboxed 'IntArray's via bulk
'copyByteArray#' and zero-copy 'unsafeFreezeByteArray#' with zero runtime
bounds checks.
-}
appendIntArray :: forall {m :: Nat} {n :: Nat}. IntArray m -> IntArray n -> IntArray (plus m n)
appendIntArray (UnsafeMkIntArray ba1#) (UnsafeMkIntArray ba2#) =
    let !bytes1# = sizeofByteArray# ba1#
        !bytes2# = sizeofByteArray# ba2#
     in runRW#
            ( \s0 -> case newByteArray# (bytes1# +# bytes2#) s0 of
                (# s1, dst# #) -> case copyByteArray# ba1# 0# dst# 0# bytes1# s1 of
                    s2 -> case copyByteArray# ba2# 0# dst# bytes1# bytes2# s2 of
                        s3 -> case unsafeFreezeByteArray# dst# s3 of
                            (# _, res# #) -> UnsafeMkIntArray res#
            )
{-# INLINE appendIntArray #-}

-- | Bulk byte-slice helper copying @lenBytes#@ starting at @offBytes#@ into a fresh 'ByteArray#'.
cloneByteSlice# :: ByteArray# -> Int# -> Int# -> ByteArray#
cloneByteSlice# src# offBytes# lenBytes# =
    runRW#
        ( \s0 -> case newByteArray# lenBytes# s0 of
            (# s1, dst# #) -> case copyByteArray# src# offBytes# dst# 0# lenBytes# s1 of
                s2 -> case unsafeFreezeByteArray# dst# s2 of
                    (# _, res# #) -> res#
        )
{-# INLINE cloneByteSlice# #-}

{- | Extract a verified unboxed slice of length @len@ starting at offset @off@
via bulk 'copyByteArray#' and zero-copy 'unsafeFreezeByteArray#' with zero
runtime bounds checks.
-}
sliceIntArray ::
    forall {n :: Nat}.
    foreach (off :: Nat) ->
    foreach (len :: Nat) ->
    LE (plus off len) n ->
    IntArray n ->
    IntArray len
sliceIntArray off len _ (UnsafeMkIntArray src#) =
    UnsafeMkIntArray (cloneByteSlice# src# (intBytes# (natToInt# off)) (intBytes# (natToInt# len)))
{-# INLINE sliceIntArray #-}

-- | Take the first @m@ elements of an @IntArray (plus m n)@ via bulk 'copyByteArray#'.
takeIntArray :: forall {n :: Nat}. foreach (m :: Nat) -> IntArray (plus m n) -> IntArray m
takeIntArray m (UnsafeMkIntArray src#) =
    UnsafeMkIntArray (cloneByteSlice# src# 0# (intBytes# (natToInt# m)))
{-# INLINE takeIntArray #-}

-- | Drop the first @m@ elements of an @IntArray (plus m n)@ via bulk 'copyByteArray#'.
dropIntArray :: forall {n :: Nat}. foreach (m :: Nat) -> IntArray (plus m n) -> IntArray n
dropIntArray m (UnsafeMkIntArray src#) =
    let !offBytes# = intBytes# (natToInt# m)
        !remBytes# = sizeofByteArray# src# -# offBytes#
     in UnsafeMkIntArray (cloneByteSlice# src# offBytes# remBytes#)
{-# INLINE dropIntArray #-}

-- | Split an @IntArray (plus m n)@ at offset @m@ into two bulk-copied unboxed slices.
splitAtIntArray :: forall {n :: Nat}. foreach (m :: Nat) -> IntArray (plus m n) -> (IntArray m, IntArray n)
splitAtIntArray m (UnsafeMkIntArray src#) =
    let !offBytes# = intBytes# (natToInt# m)
        !remBytes# = sizeofByteArray# src# -# offBytes#
     in ( UnsafeMkIntArray (cloneByteSlice# src# 0# offBytes#)
        , UnsafeMkIntArray (cloneByteSlice# src# offBytes# remBytes#)
        )
{-# INLINE splitAtIntArray #-}
