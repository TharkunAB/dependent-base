{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}

{- | Length-indexed zero-copy byte slices ('ByteSlice') and linear mutable byte
buffers ('MByteBuffer') backed by 'ByteArray#' and 'MutableByteArray#', with
O(1) zero-copy slicing, native 'compareByteArrays#' equality and ordering,
unboxed FNV-1a hashing, zero runtime bounds checks, and zero-copy safe
freezing.
-}
module Data.ByteSlice.Dependent (
    -- * Byte slice and buffer types
    ByteSlice,
    MByteBuffer,
    SomeByteSlice,
    Ix,
    lengthBytes,
    mkByteIx,

    -- * Construction and conversion
    emptyBytes,
    replicateBytes,
    fromWord8ListExact,
    fromWord8List,
    fromAsciiString,
    toWord8ListBytes,
    toAsciiString,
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

    -- * Linear mutable byte buffer operations
    allocMByteBuffer,
    thawByteSlice,
    readMWord8Ix,
    writeMWord8Ix,
    freezeMByteBuffer,
) where

import Data.Array.Dependent.Internal (Ix)
import Data.ByteSlice.Dependent.Internal (
    ByteSlice,
    MByteBuffer,
    SomeByteSlice,
    allocMByteBuffer,
    appendBytes,
    compareBytes,
    copySliceBytes,
    dropBytes,
    emptyBytes,
    eqBytes,
    findWord8Bytes,
    foldlBytes,
    freezeMByteBuffer,
    fromWord8List,
    fromWord8ListExact,
    hashBytes,
    indexWord8,
    indexWord8At,
    indexWord8Ix,
    lengthBytes,
    mkByteIx,
    readMWord8Ix,
    replicateBytes,
    sliceBytes,
    splitAtBytes,
    takeBytes,
    thawByteSlice,
    toWord8ListBytes,
    writeMWord8Ix,
 )
import Data.Char (Char, chr, ord)
import Data.Word (Word8)
import Prelude (String, fromIntegral, map, (.))

-- | Pack an ASCII 'String' into a length-indexed 'SomeByteSlice'.
fromAsciiString :: String -> SomeByteSlice
fromAsciiString = fromWord8List . map (fromIntegral . ord)

-- | Decode a byte slice into an ASCII/Latin-1 'String'.
toAsciiString :: ByteSlice n -> String
toAsciiString = map (chr . fromIntegral :: Word8 -> Char) . toWord8ListBytes
