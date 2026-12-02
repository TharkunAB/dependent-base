{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Linear capacity- and write-position-indexed mutable byte buffers
('ByteBuffer') backed by @MutableByteArray#@.

A @ByteBuffer pos cap@ tracks both its static write cursor @pos :: Nat@ and
its fixed byte capacity @cap :: Nat@ in its type, combining @-XDependentTypes@
(compile-time overflow freedom via 'LTNat' and 'LE') with @dependent-linear@ /
@linear-base@ (unique linear ownership preventing aliasing and use-after-freeze,
ending in O(1) zero-copy 'freezeBuf' to 'ByteSlice').
-}
module Data.Buffer.Linear.Dependent (
    -- * Capacity- and cursor-indexed linear byte buffer
    ByteBuffer,
    withByteBuffer,
    posByteBuffer,
    capByteBuffer,
    remainingByteBuffer,

    -- * Zero-bounds-check writes and bulk operations
    writeWord8Buf,
    writeSliceBuf,
    writeUtf8Buf,
    fillWord8Buf,
    resetBuf,

    -- * Zero-copy freezing and disposal
    freezeBuf,
    consumeBuf,
) where

import Data.Array.Dependent.Internal (natToInt#)
import Data.ByteSlice.Dependent.Internal (ByteSlice (..))
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (LE, LTNat, Nat (..), plus)
import Data.Text.UTF8.Dependent (Utf8Text, asByteSliceUtf8)
import GHC.Exts (
    Int (..),
    Int#,
    MutableByteArray#,
    RealWorld,
    copyByteArray#,
    newByteArray#,
    runRW#,
    setByteArray#,
    unsafeFreezeByteArray#,
    word2Int#,
    word8ToWord#,
    writeWord8Array#,
    (+#),
    (-#),
 )
import GHC.Word (Word8 (..))
import Unsafe.Coerce (unsafeCoerce)
import Prelude (($))

{- Note [Capacity- and cursor-indexed linear ByteBuffer]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A @ByteBuffer pos cap@ stores:
- @pos# :: Int#@ equal to @natToInt# pos@ (the current write cursor);
- @cap# :: Int#@ equal to @natToInt# cap@ (the backing buffer capacity);
- @mba# :: MutableByteArray# RealWorld@ of exact byte length @cap#@.

Invariants:
1. Bounds freedom: @0# <= pos# <= cap#@ holds at every state. 'writeWord8Buf'
   requires @LTNat pos cap@ (@pos# < cap#@), and 'writeSliceBuf'/'fillWord8Buf'
   require @LE (plus pos len) cap@ (@pos# + len# <= cap#@). Every
   @writeWord8Array#@, @copyByteArray#@, and @setByteArray#@ therefore executes
   with zero runtime bounds checks and zero risk of buffer overflow.
2. Linear ownership and zero-copy freeze: 'withByteBuffer' grants the caller
   the sole linear handle starting at @pos = Zero@. 'resetBuf' resets the write
   cursor to @Zero@ in O(1) for buffer reuse without reallocation. 'freezeBuf'
   consumes the unique handle and calls @unsafeFreezeByteArray#@, returning a
   @ByteSlice pos@ spanning @[0 .. pos - 1]@ with zero byte copying.
-}

-- | Linearly owned mutable byte buffer at write cursor @pos@ within capacity @cap@.
type role ByteBuffer nominal nominal
data ByteBuffer (pos :: Nat) (cap :: Nat)
    = UnsafeMkByteBuffer !Int# !Int# !(MutableByteArray# RealWorld)

{- | Allocate a zero-initialised linear 'ByteBuffer' of capacity @cap@, run a
linear builder scope, and return its unrestricted result.
-}
withByteBuffer ::
    forall r.
    foreach (cap :: Nat) ->
    (ByteBuffer Zero cap %1 -> Ur r) %1 ->
    r
withByteBuffer cap k =
    let cap# = natToInt# cap
        !buf = runRW# $ \s0 ->
            case newByteArray# cap# s0 of
                (# s1, mba# #) ->
                    case setByteArray# mba# 0# cap# 0# s1 of
                        _ -> UnsafeMkByteBuffer 0# cap# mba#
     in case k buf of
            Ur res -> res
{-# INLINE withByteBuffer #-}

-- | Query the current write cursor @pos@ in O(1) while returning the buffer handle.
posByteBuffer :: ByteBuffer pos cap %1 -> (Ur Int, ByteBuffer pos cap)
posByteBuffer = unsafeCoerce posByteBufferUnrestricted
{-# INLINE posByteBuffer #-}

posByteBufferUnrestricted :: ByteBuffer pos cap -> (Ur Int, ByteBuffer pos cap)
posByteBufferUnrestricted buf@(UnsafeMkByteBuffer pos# _ _) = (Ur (I# pos#), buf)
{-# INLINE posByteBufferUnrestricted #-}

-- | Query the fixed capacity @cap@ in O(1) while returning the buffer handle.
capByteBuffer :: ByteBuffer pos cap %1 -> (Ur Int, ByteBuffer pos cap)
capByteBuffer = unsafeCoerce capByteBufferUnrestricted
{-# INLINE capByteBuffer #-}

capByteBufferUnrestricted :: ByteBuffer pos cap -> (Ur Int, ByteBuffer pos cap)
capByteBufferUnrestricted buf@(UnsafeMkByteBuffer _ cap# _) = (Ur (I# cap#), buf)
{-# INLINE capByteBufferUnrestricted #-}

-- | Query the remaining writable bytes @cap - pos@ in O(1).
remainingByteBuffer :: ByteBuffer pos cap %1 -> (Ur Int, ByteBuffer pos cap)
remainingByteBuffer = unsafeCoerce remainingByteBufferUnrestricted
{-# INLINE remainingByteBuffer #-}

remainingByteBufferUnrestricted :: ByteBuffer pos cap -> (Ur Int, ByteBuffer pos cap)
remainingByteBufferUnrestricted buf@(UnsafeMkByteBuffer pos# cap# _) =
    (Ur (I# (cap# -# pos#)), buf)
{-# INLINE remainingByteBufferUnrestricted #-}

{- | Write one 'Word8' at the current cursor with zero runtime bounds checks,
advancing @pos@ to @Succ pos@.
-}
writeWord8Buf ::
    LTNat pos cap ->
    Word8 ->
    ByteBuffer pos cap %1 ->
    ByteBuffer (Succ pos) cap
writeWord8Buf _ w = unsafeCoerce (writeWord8BufUnrestricted w)
{-# INLINE writeWord8Buf #-}

writeWord8BufUnrestricted ::
    Word8 ->
    ByteBuffer pos cap ->
    ByteBuffer (Succ pos) cap
writeWord8BufUnrestricted (W8# b#) (UnsafeMkByteBuffer pos# cap# mba#) =
    runRW# $ \s ->
        case writeWord8Array# mba# pos# b# s of
            _ -> UnsafeMkByteBuffer (pos# +# 1#) cap# mba#
{-# INLINE writeWord8BufUnrestricted #-}

{- | Bulk-copy a length-indexed 'ByteSlice' into the buffer via @copyByteArray#@
with zero runtime bounds checks, advancing @pos@ to @plus pos len@.
-}
writeSliceBuf ::
    LE (plus pos len) cap ->
    ByteSlice len ->
    ByteBuffer pos cap %1 ->
    ByteBuffer (plus pos len) cap
writeSliceBuf _ sl = unsafeCoerce (writeSliceBufUnrestricted sl)
{-# INLINE writeSliceBuf #-}

writeSliceBufUnrestricted ::
    ByteSlice len ->
    ByteBuffer pos cap ->
    ByteBuffer (plus pos len) cap
writeSliceBufUnrestricted (UnsafeMkByteSlice off# len# ba#) (UnsafeMkByteBuffer pos# cap# mba#) =
    runRW# $ \s ->
        case copyByteArray# ba# off# mba# pos# len# s of
            _ -> UnsafeMkByteBuffer (pos# +# len#) cap# mba#
{-# INLINE writeSliceBufUnrestricted #-}

{- | Bulk-copy a validated 'Utf8Text' into the buffer via @copyByteArray#@ with
zero runtime bounds checks, advancing @pos@ to @plus pos len@.
-}
writeUtf8Buf ::
    LE (plus pos len) cap ->
    Utf8Text len ->
    ByteBuffer pos cap %1 ->
    ByteBuffer (plus pos len) cap
writeUtf8Buf pf txt = writeSliceBuf pf (asByteSliceUtf8 txt)
{-# INLINE writeUtf8Buf #-}

{- | Fill @len@ bytes at the current cursor with byte @w@ via @setByteArray#@
with zero runtime bounds checks, advancing @pos@ to @plus pos len@.
-}
fillWord8Buf ::
    foreach (len :: Nat) ->
    LE (plus pos len) cap ->
    Word8 ->
    ByteBuffer pos cap %1 ->
    ByteBuffer (plus pos len) cap
fillWord8Buf len _ w = unsafeCoerce (fillWord8BufUnrestricted (natToInt# len) w)
{-# INLINE fillWord8Buf #-}

fillWord8BufUnrestricted ::
    Int# ->
    Word8 ->
    ByteBuffer pos cap ->
    ByteBuffer (plus pos len) cap
fillWord8BufUnrestricted len# (W8# b#) (UnsafeMkByteBuffer pos# cap# mba#) =
    let fillInt# = word2Int# (word8ToWord# b#)
     in runRW# $ \s ->
            case setByteArray# mba# pos# len# fillInt# s of
                _ -> UnsafeMkByteBuffer (pos# +# len#) cap# mba#
{-# INLINE fillWord8BufUnrestricted #-}

-- | Reset the write cursor to 'Zero' in O(1), reusing the backing allocation.
resetBuf :: ByteBuffer pos cap %1 -> ByteBuffer Zero cap
resetBuf = unsafeCoerce resetBufUnrestricted
{-# INLINE resetBuf #-}

resetBufUnrestricted :: ByteBuffer pos cap -> ByteBuffer Zero cap
resetBufUnrestricted (UnsafeMkByteBuffer _ cap# mba#) =
    UnsafeMkByteBuffer 0# cap# mba#
{-# INLINE resetBufUnrestricted #-}

{- | Consume the unique linear 'ByteBuffer' and freeze it in O(1) without
copying, returning an immutable 'ByteSlice' spanning the @pos@ written bytes.
-}
freezeBuf :: ByteBuffer pos cap %1 -> Ur (ByteSlice pos)
freezeBuf = unsafeCoerce freezeBufUnrestricted
{-# INLINE freezeBuf #-}

freezeBufUnrestricted :: ByteBuffer pos cap -> Ur (ByteSlice pos)
freezeBufUnrestricted (UnsafeMkByteBuffer pos# _ mba#) =
    runRW# $ \s ->
        case unsafeFreezeByteArray# mba# s of
            (# _, ba# #) -> Ur (UnsafeMkByteSlice 0# pos# ba#)
{-# INLINE freezeBufUnrestricted #-}

-- | Consume and discard a linear 'ByteBuffer' handle.
consumeBuf :: ByteBuffer pos cap %1 -> Ur ()
consumeBuf = unsafeCoerce consumeBufUnrestricted
{-# INLINE consumeBuf #-}

consumeBufUnrestricted :: ByteBuffer pos cap -> Ur ()
consumeBufUnrestricted _ = Ur ()
{-# INLINE consumeBufUnrestricted #-}
