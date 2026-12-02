{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Trusted primop core for length-indexed zero-copy byte slices ('ByteSlice')
and linear mutable byte buffers ('MByteBuffer') backed by 'ByteArray#' and
'MutableByteArray#', with O(1) zero-copy slicing, native 'compareByteArrays#'
equality/ordering, unboxed FNV-1a hashing, zero runtime bounds checks, and
zero-copy 'freezeMByteBuffer'.
-}
module Data.ByteSlice.Dependent.Internal (
    -- * Byte slice and linear buffer types
    ByteSlice (..),
    MByteBuffer (..),
    SomeByteSlice,
    lengthBytes,
    mkByteIx,

    -- * Construction and conversion
    emptyBytes,
    replicateBytes,
    fromWord8ListExact,
    fromWord8List,
    toWord8ListBytes,
    copySliceBytes,

    -- * Zero-bounds-check indexing and O(1) zero-copy slicing
    indexWord8Ix,
    indexWord8,
    indexWord8At,
    sliceBytes,
    takeBytes,
    dropBytes,
    splitAtBytes,
    appendBytes,

    -- * Comparison, search, folding, and hashing
    eqBytes,
    compareBytes,
    findWord8Bytes,
    foldlBytes,
    hashBytes,

    -- * Linear mutable byte buffer primitives
    allocMByteBuffer,
    thawByteSlice,
    readMWord8Ix,
    writeMWord8Ix,
    freezeMByteBuffer,
) where

import Data.Array.Dependent.Internal (Ix (..), finToIx, ltToIx, natToInt#)
import Data.Fin.Dependent (Fin)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (LE, LTNat, Nat (..), plus)
import Data.Sigma.Dependent (Sigma (Pair))
import GHC.Exts (
    ByteArray#,
    Int (..),
    Int#,
    MutableByteArray#,
    RealWorld,
    State#,
    Word (..),
    Word#,
    Word8#,
    compareByteArrays#,
    copyByteArray#,
    eqWord8#,
    indexWord8Array#,
    newByteArray#,
    readWord8Array#,
    runRW#,
    setByteArray#,
    timesWord#,
    unsafeFreezeByteArray#,
    word2Int#,
    word8ToWord#,
    writeWord8Array#,
    xor#,
    (+#),
    (-#),
    (<#),
    (==#),
    (>#),
    (>=#),
 )
import GHC.Word (Word8 (..))
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Bool (..), Eq (..), Maybe (..), Ord (..), Ordering (..), otherwise, ($))

{- Note [Length-indexed zero-copy ByteSlice]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A @ByteSlice n@ packs an unboxed byte offset @off#@, an unboxed length
@len# == natToInt# n@, and a backing @ByteArray#@ whose size is at least
@off# +# len#@.

Slicing ('sliceBytes', 'takeBytes', 'dropBytes', 'splitAtBytes') runs in O(1)
with zero byte copies by adjusting @off#@ and @len#@ while sharing the
backing @ByteArray#@. 'copySliceBytes' compacts a sub-slice into a freshly
allocated buffer of exact size @len#@ when releasing a larger parent array.
Equality and lexicographical ordering delegate directly to GHC's native
'compareByteArrays#' primop.
-}

-- | Immutable length-indexed slice over a 'ByteArray#'.
type role ByteSlice nominal
data ByteSlice (n :: Nat) = UnsafeMkByteSlice !Int# !Int# !ByteArray#

instance Eq (ByteSlice n) where
    (==) = eqBytes

instance Ord (ByteSlice n) where
    compare = compareBytes

-- | Existentially length-packed byte slice paired with its runtime 'Nat' length.
type SomeByteSlice = some (n :: Nat) | ByteSlice n

-- | Linearly owned mutable byte buffer of exact length @n@.
type role MByteBuffer nominal
data MByteBuffer (n :: Nat) = UnsafeMkMByteBuffer !Int# !(MutableByteArray# RealWorld)

-- | Return the byte length @n@ as a runtime 'Int' in O(1).
lengthBytes :: ByteSlice n -> Int
lengthBytes (UnsafeMkByteSlice _ len# _) = I# len#
{-# INLINE lengthBytes #-}

-- | Validate a runtime 'Int' against a byte slice's length @n@.
mkByteIx :: Int -> ByteSlice n -> Maybe (Ix n)
mkByteIx (I# i#) (UnsafeMkByteSlice _ len# _) =
    case i# >=# 0# of
        1# -> case i# <# len# of
            1# -> Just (UnsafeMkIx i#)
            _ -> Nothing
        _ -> Nothing
{-# INLINE mkByteIx #-}

-- | Empty zero-length byte slice.
emptyBytes :: ByteSlice Zero
emptyBytes = runRW# $ \s0 ->
    case newByteArray# 0# s0 of
        (# s1, mba# #) ->
            case unsafeFreezeByteArray# mba# s1 of
                (# _, ba# #) -> UnsafeMkByteSlice 0# 0# ba#

-- | Allocate a byte slice of length @n@ filled with one byte value.
replicateBytes :: foreach (n :: Nat) -> Word8 -> ByteSlice n
replicateBytes n (W8# b#) =
    let len# = natToInt# n
        fillInt# = word2Int# (word8ToWord# b#)
     in runRW# $ \s0 ->
            case newByteArray# len# s0 of
                (# s1, mba# #) ->
                    case setByteArray# mba# 0# len# fillInt# s1 of
                        s2 -> case unsafeFreezeByteArray# mba# s2 of
                            (# _, ba# #) -> UnsafeMkByteSlice 0# len# ba#

writeListBytesLoop# ::
    MutableByteArray# RealWorld ->
    Int# ->
    Int# ->
    [Word8] ->
    State# RealWorld ->
    (# State# RealWorld, Int# #)
writeListBytesLoop# _ len# i# [] s = (# s, i# ==# len# #)
writeListBytesLoop# mba# len# i# (W8# b# : rest) s
    | 1# <- i# <# len# =
        case writeWord8Array# mba# i# b# s of
            s1 -> writeListBytesLoop# mba# len# (i# +# 1#) rest s1
    | otherwise = (# s, 0# #)

-- | Build a byte slice of exact length @n@ from a list of 'Word8' bytes.
fromWord8ListExact :: foreach (n :: Nat) -> [Word8] -> Maybe (ByteSlice n)
fromWord8ListExact n xs =
    let len# = natToInt# n
     in runRW# $ \s0 ->
            case newByteArray# len# s0 of
                (# s1, mba# #) ->
                    case writeListBytesLoop# mba# len# 0# xs s1 of
                        (# s2, ok# #) ->
                            case ok# of
                                1# -> case unsafeFreezeByteArray# mba# s2 of
                                    (# _, ba# #) -> Just (UnsafeMkByteSlice 0# len# ba#)
                                _ -> Nothing

listLenNat :: [a] -> Nat
listLenNat [] = Zero
listLenNat (_ : rest) = Succ (listLenNat rest)

-- | Pack an arbitrary list of 'Word8' bytes into a length-indexed 'SomeByteSlice'.
fromWord8List :: [Word8] -> SomeByteSlice
fromWord8List xs = go (listLenNat xs)
  where
    go :: foreach (n :: Nat) -> SomeByteSlice
    go n =
        let len# = natToInt# n
            bs = runRW# $ \s0 ->
                case newByteArray# len# s0 of
                    (# s1, mba# #) ->
                        case writeListBytesLoop# mba# len# 0# xs s1 of
                            (# s2, _ #) ->
                                case unsafeFreezeByteArray# mba# s2 of
                                    (# _, ba# #) -> UnsafeMkByteSlice 0# len# ba#
         in Pair n bs

toWord8ListLoop# :: ByteArray# -> Int# -> Int# -> [Word8] -> [Word8]
toWord8ListLoop# ba# off# i# acc
    | 1# <- i# <# 0# = acc
    | otherwise =
        let !w = W8# (indexWord8Array# ba# (off# +# i#))
         in toWord8ListLoop# ba# off# (i# -# 1#) (w : acc)

-- | Extract all bytes of a slice into an ordinary list.
toWord8ListBytes :: ByteSlice n -> [Word8]
toWord8ListBytes (UnsafeMkByteSlice off# len# ba#) =
    toWord8ListLoop# ba# off# (len# -# 1#) []

-- | Copy a sub-slice into a freshly compacted 'ByteArray#' of exact size @n@.
copySliceBytes :: ByteSlice n -> ByteSlice n
copySliceBytes (UnsafeMkByteSlice off# len# ba#) =
    runRW# $ \s0 ->
        case newByteArray# len# s0 of
            (# s1, mba# #) ->
                case copyByteArray# ba# off# mba# 0# len# s1 of
                    s2 -> case unsafeFreezeByteArray# mba# s2 of
                        (# _, ba'# #) -> UnsafeMkByteSlice 0# len# ba'#

-- | Read a byte at a verified machine-word index in O(1) without bounds checks.
indexWord8Ix :: Ix n -> ByteSlice n -> Word8
indexWord8Ix (UnsafeMkIx i#) (UnsafeMkByteSlice off# _ ba#) =
    W8# (indexWord8Array# ba# (off# +# i#))
{-# INLINE indexWord8Ix #-}

-- | Read a byte at a 'Fin' index in O(1) without bounds checks.
indexWord8 :: Fin n -> ByteSlice n -> Word8
indexWord8 i = indexWord8Ix (finToIx i)
{-# INLINE indexWord8 #-}

-- | Read a byte at a Peano position @i@ proved strictly below @n@.
indexWord8At :: forall {n :: Nat}. foreach (i :: Nat) -> LTNat i n -> ByteSlice n -> Word8
indexWord8At i lt = indexWord8Ix (ltToIx i lt)
{-# INLINE indexWord8At #-}

-- | Extract a contiguous sub-slice @[off .. off + len - 1]@ in O(1) with zero copying.
sliceBytes ::
    forall {n :: Nat}.
    foreach (off :: Nat) ->
    foreach (len :: Nat) ->
    LE (plus off len) n ->
    ByteSlice n ->
    ByteSlice len
sliceBytes off len _ (UnsafeMkByteSlice baseOff# _ ba#) =
    UnsafeMkByteSlice (baseOff# +# natToInt# off) (natToInt# len) ba#
{-# INLINE sliceBytes #-}

-- | Take the prefix of length @k@ in O(1) with zero copying.
takeBytes ::
    forall {m :: Nat}.
    foreach (k :: Nat) ->
    ByteSlice (plus k m) ->
    ByteSlice k
takeBytes k (UnsafeMkByteSlice baseOff# _ ba#) =
    UnsafeMkByteSlice baseOff# (natToInt# k) ba#
{-# INLINE takeBytes #-}

-- | Drop the prefix of length @k@ in O(1) with zero copying.
dropBytes ::
    forall {m :: Nat}.
    foreach (k :: Nat) ->
    ByteSlice (plus k m) ->
    ByteSlice m
dropBytes k (UnsafeMkByteSlice baseOff# len# ba#) =
    let k# = natToInt# k
     in UnsafeMkByteSlice (baseOff# +# k#) (len# -# k#) ba#
{-# INLINE dropBytes #-}

-- | Split a byte slice at @k@ into two O(1) zero-copy views.
splitAtBytes ::
    forall {m :: Nat}.
    foreach (k :: Nat) ->
    ByteSlice (plus k m) ->
    (ByteSlice k, ByteSlice m)
splitAtBytes k (UnsafeMkByteSlice baseOff# len# ba#) =
    let k# = natToInt# k
     in (UnsafeMkByteSlice baseOff# k# ba#, UnsafeMkByteSlice (baseOff# +# k#) (len# -# k#) ba#)
{-# INLINE splitAtBytes #-}

-- | Concatenate two byte slices using two bulk 'copyByteArray#' primops.
appendBytes :: ByteSlice m -> ByteSlice n -> ByteSlice (plus m n)
appendBytes (UnsafeMkByteSlice off1# len1# ba1#) (UnsafeMkByteSlice off2# len2# ba2#) =
    let total# = len1# +# len2#
     in runRW# $ \s0 ->
            case newByteArray# total# s0 of
                (# s1, dst# #) ->
                    case copyByteArray# ba1# off1# dst# 0# len1# s1 of
                        s2 -> case copyByteArray# ba2# off2# dst# len1# len2# s2 of
                            s3 -> case unsafeFreezeByteArray# dst# s3 of
                                (# _, ba# #) -> UnsafeMkByteSlice 0# total# ba#

-- | Native byte-array equality via 'compareByteArrays#'.
eqBytes :: ByteSlice n -> ByteSlice n -> Bool
eqBytes (UnsafeMkByteSlice off1# len# ba1#) (UnsafeMkByteSlice off2# _ ba2#) =
    case compareByteArrays# ba1# off1# ba2# off2# len# of
        0# -> True
        _ -> False
{-# INLINE eqBytes #-}

-- | Native lexicographical ordering via 'compareByteArrays#'.
compareBytes :: ByteSlice n -> ByteSlice n -> Ordering
compareBytes (UnsafeMkByteSlice off1# len# ba1#) (UnsafeMkByteSlice off2# _ ba2#) =
    let cmp# = compareByteArrays# ba1# off1# ba2# off2# len#
     in case cmp# <# 0# of
            1# -> LT
            _ -> case cmp# ># 0# of
                1# -> GT
                _ -> EQ
{-# INLINE compareBytes #-}

findWord8Loop# :: ByteArray# -> Int# -> Int# -> Word8# -> Int# -> Maybe (Ix n)
findWord8Loop# ba# off# len# target# i#
    | 1# <- i# <# len# =
        case eqWord8# (indexWord8Array# ba# (off# +# i#)) target# of
            1# -> Just (UnsafeMkIx i#)
            _ -> findWord8Loop# ba# off# len# target# (i# +# 1#)
    | otherwise = Nothing

-- | Find the first occurrence of byte @w@ in a slice, returning a verified 'Ix'.
findWord8Bytes :: Word8 -> ByteSlice n -> Maybe (Ix n)
findWord8Bytes (W8# target#) (UnsafeMkByteSlice off# len# ba#) =
    findWord8Loop# ba# off# len# target# 0#

foldlBytesLoop# :: (b -> Word8 -> b) -> ByteArray# -> Int# -> Int# -> Int# -> b -> b
foldlBytesLoop# f ba# off# len# i# !acc
    | 1# <- i# <# len# =
        let !w = W8# (indexWord8Array# ba# (off# +# i#))
         in foldlBytesLoop# f ba# off# len# (i# +# 1#) (f acc w)
    | otherwise = acc

-- | Strict left fold over all bytes of a slice.
foldlBytes :: (b -> Word8 -> b) -> b -> ByteSlice n -> b
foldlBytes f z (UnsafeMkByteSlice off# len# ba#) =
    foldlBytesLoop# f ba# off# len# 0# z

hashBytesLoop# :: ByteArray# -> Int# -> Int# -> Int# -> Word# -> Word#
hashBytesLoop# ba# off# len# i# h#
    | 1# <- i# <# len# =
        let b# = word8ToWord# (indexWord8Array# ba# (off# +# i#))
            h1# = xor# h# b#
            h2# = timesWord# h1# 1099511628211##
         in hashBytesLoop# ba# off# len# (i# +# 1#) h2#
    | otherwise = h#

-- | Compute a 64-bit FNV-1a hash over a byte slice in an unboxed 'Word#' loop.
hashBytes :: ByteSlice n -> Word
hashBytes (UnsafeMkByteSlice off# len# ba#) =
    W# (hashBytesLoop# ba# off# len# 0# 14695981039346656037##)

-- | Allocate a linearly owned mutable byte buffer filled with an initial byte.
allocMByteBuffer ::
    forall r.
    foreach (n :: Nat) ->
    Word8 ->
    (MByteBuffer n %1 -> Ur r) %1 ->
    r
allocMByteBuffer n (W8# b#) k =
    let len# = natToInt# n
        fillInt# = word2Int# (word8ToWord# b#)
        !mbuf = runRW# $ \s0 ->
            case newByteArray# len# s0 of
                (# s1, mba# #) ->
                    case setByteArray# mba# 0# len# fillInt# s1 of
                        _ -> UnsafeMkMByteBuffer len# mba#
     in case k mbuf of
            Ur res -> res
{-# INLINE allocMByteBuffer #-}

-- | Copy an immutable byte slice into a fresh linearly owned mutable byte buffer.
thawByteSlice ::
    forall {n :: Nat} r.
    ByteSlice n ->
    (MByteBuffer n %1 -> Ur r) %1 ->
    r
thawByteSlice (UnsafeMkByteSlice off# len# ba#) k =
    let !mbuf = runRW# $ \s0 ->
            case newByteArray# len# s0 of
                (# s1, mba# #) ->
                    case copyByteArray# ba# off# mba# 0# len# s1 of
                        _ -> UnsafeMkMByteBuffer len# mba#
     in case k mbuf of
            Ur res -> res
{-# INLINE thawByteSlice #-}

-- | Read one byte from a linear mutable byte buffer without bounds checks.
readMWord8Ix :: Ix n -> MByteBuffer n %1 -> (Ur Word8, MByteBuffer n)
readMWord8Ix i = unsafeCoerce (readMWord8IxUnrestricted i)
{-# INLINE readMWord8Ix #-}

readMWord8IxUnrestricted :: Ix n -> MByteBuffer n -> (Ur Word8, MByteBuffer n)
readMWord8IxUnrestricted (UnsafeMkIx i#) buf@(UnsafeMkMByteBuffer _ mba#) =
    runRW# $ \s ->
        case readWord8Array# mba# i# s of
            (# _, b# #) -> (Ur (W8# b#), buf)
{-# INLINE readMWord8IxUnrestricted #-}

-- | Write one byte into a linear mutable byte buffer without bounds checks.
writeMWord8Ix :: Ix n -> Word8 -> MByteBuffer n %1 -> MByteBuffer n
writeMWord8Ix i w = unsafeCoerce (writeMWord8IxUnrestricted i w)
{-# INLINE writeMWord8Ix #-}

writeMWord8IxUnrestricted :: Ix n -> Word8 -> MByteBuffer n -> MByteBuffer n
writeMWord8IxUnrestricted (UnsafeMkIx i#) (W8# b#) buf@(UnsafeMkMByteBuffer _ mba#) =
    runRW# $ \s ->
        case writeWord8Array# mba# i# b# s of
            _ -> buf
{-# INLINE writeMWord8IxUnrestricted #-}

-- | Consume a linear mutable byte buffer and freeze it in O(1) without copying.
freezeMByteBuffer :: MByteBuffer n %1 -> Ur (ByteSlice n)
freezeMByteBuffer = unsafeCoerce freezeMByteBufferUnrestricted
{-# INLINE freezeMByteBuffer #-}

freezeMByteBufferUnrestricted :: MByteBuffer n -> Ur (ByteSlice n)
freezeMByteBufferUnrestricted (UnsafeMkMByteBuffer len# mba#) =
    runRW# $ \s ->
        case unsafeFreezeByteArray# mba# s of
            (# _, ba# #) -> Ur (UnsafeMkByteSlice 0# len# ba#)
{-# INLINE freezeMByteBufferUnrestricted #-}
