{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}

{- | Length-indexed validated UTF-8 text ('Utf8Text') backed by zero-copy
'ByteSlice' buffers. Every 'Utf8Text' value is statically indexed by its
exact byte length @n :: Nat@ and validated against RFC 3629 UTF-8 rules at
construction (rejecting overlong encodings, UTF-16 surrogates, out-of-range
code points above @U+10FFFF@, and truncated multibyte sequences).

Because UTF-8 preserves Unicode code-point order under unsigned byte
comparison, 'Eq' and 'Ord' delegate directly to GHC's native
@compareByteArrays#@ primop via 'ByteSlice'.
-}
module Data.Text.UTF8.Dependent (
    -- * Validated UTF-8 text types
    Utf8Text,
    SomeUtf8Text,
    asByteSliceUtf8,
    byteLengthUtf8,
    charLengthUtf8,
    isAsciiUtf8,

    -- * Construction, validation, and decoding
    emptyUtf8,
    validateUtf8,
    fromStringUtf8,
    fromAsciiExactUtf8,
    toStringUtf8,
    foldlCharsUtf8,

    -- * Composition, comparison, and hashing
    appendUtf8,
    eqUtf8,
    compareUtf8,
    isPrefixOfUtf8,
    hashUtf8,
) where

import Data.Bits (shiftR, (.&.), (.|.))
import Data.ByteSlice.Dependent.Internal (
    ByteSlice (..),
    appendBytes,
    compareBytes,
    emptyBytes,
    eqBytes,
    fromWord8List,
    fromWord8ListExact,
    hashBytes,
    lengthBytes,
 )
import Data.Char (Char, ord)
import Data.Nat.Dependent (Nat (..), plus)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Word (Word8)
import GHC.Exts (
    ByteArray#,
    Char (..),
    Int (..),
    Int#,
    andI#,
    chr#,
    compareByteArrays#,
    indexWord8Array#,
    orI#,
    uncheckedIShiftL#,
    word2Int#,
    word8ToWord#,
    (+#),
    (<#),
    (<=#),
    (==#),
    (>=#),
 )
import Prelude (
    Bool (..),
    Eq (..),
    Maybe (..),
    Ord (..),
    Ordering,
    String,
    Word,
    concatMap,
    fromIntegral,
    map,
    otherwise,
    reverse,
    (&&),
    (.),
    (<),
    (<=),
    (>=),
 )

{- Note [RFC 3629 validated byte-indexed UTF-8]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'Utf8Text' is a zero-cost @newtype@ over 'ByteSlice'. The constructor
'UnsafeMkUtf8Text' is kept module-private so every 'Utf8Text' satisfies the
RFC 3629 UTF-8 well-formedness invariant:

- 1-byte sequences: @0x00..0x7F@.
- 2-byte sequences: @0xC2..0xDF@ followed by @0x80..0xBF@.
- 3-byte sequences:
    * @0xE0@ followed by @0xA0..0xBF@, @0x80..0xBF@ (no overlongs);
    * @0xE1..0xEC@ or @0xEE..0xEF@ followed by two @0x80..0xBF@ bytes;
    * @0xED@ followed by @0x80..0x9F@, @0x80..0xBF@ (no UTF-16 surrogates).
- 4-byte sequences:
    * @0xF0@ followed by @0x90..0xBF@, two @0x80..0xBF@ bytes (no overlongs);
    * @0xF1..0xF3@ followed by three @0x80..0xBF@ bytes;
    * @0xF4@ followed by @0x80..0x8F@, two @0x80..0xBF@ bytes (@<= U+10FFFF@).

Concatenating two valid UTF-8 byte sequences always yields a valid UTF-8
sequence, so 'appendUtf8' needs no re-validation. Decoding ('foldlCharsUtf8'
and 'toStringUtf8') walks the underlying @ByteArray#@ directly with unboxed
@Int#@ arithmetic and 'chr#'.
-}

-- | Immutable validated UTF-8 text whose static byte length is @n :: Nat@.
newtype Utf8Text (n :: Nat) = UnsafeMkUtf8Text (ByteSlice n)

instance Eq (Utf8Text n) where
    (==) = eqUtf8

instance Ord (Utf8Text n) where
    compare = compareUtf8

-- | Existentially byte-length-packed validated UTF-8 text.
type SomeUtf8Text = some (n :: Nat) | Utf8Text n

-- | Project the underlying 'ByteSlice' in O(1) without copying.
asByteSliceUtf8 :: Utf8Text n -> ByteSlice n
asByteSliceUtf8 (UnsafeMkUtf8Text bs) = bs
{-# INLINE asByteSliceUtf8 #-}

-- | Return the exact UTF-8 byte length @n@ in O(1).
byteLengthUtf8 :: Utf8Text n -> Int
byteLengthUtf8 (UnsafeMkUtf8Text bs) = lengthBytes bs
{-# INLINE byteLengthUtf8 #-}

-- | Empty zero-byte UTF-8 text.
emptyUtf8 :: Utf8Text Zero
emptyUtf8 = UnsafeMkUtf8Text emptyBytes

readByteInt# :: ByteArray# -> Int# -> Int#
readByteInt# ba# idx# = word2Int# (word8ToWord# (indexWord8Array# ba# idx#))
{-# INLINE readByteInt# #-}

isContByte# :: Int# -> Int#
isContByte# b# = andI# b# 0xC0# ==# 0x80#
{-# INLINE isContByte# #-}

validateUtf8Loop# :: ByteArray# -> Int# -> Int# -> Bool
validateUtf8Loop# ba# end# i#
    | 1# <- i# >=# end# = True
    | otherwise = validateLead# (readByteInt# ba# i#)
  where
    validateLead# :: Int# -> Bool
    validateLead# b0#
        | 1# <- b0# <# 0x80# = validateUtf8Loop# ba# end# (i# +# 1#)
        | 1# <- b0# >=# 0xC2#
        , 1# <- b0# <=# 0xDF#
        , 1# <- (i# +# 1#) <# end#
        , 1# <- isContByte# (readByteInt# ba# (i# +# 1#)) =
            validateUtf8Loop# ba# end# (i# +# 2#)
        | 1# <- b0# ==# 0xE0#
        , 1# <- (i# +# 2#) <# end#
        , b1# <- readByteInt# ba# (i# +# 1#)
        , 1# <- b1# >=# 0xA0#
        , 1# <- b1# <=# 0xBF#
        , 1# <- isContByte# (readByteInt# ba# (i# +# 2#)) =
            validateUtf8Loop# ba# end# (i# +# 3#)
        | 1# <- b0# ==# 0xED#
        , 1# <- (i# +# 2#) <# end#
        , b1# <- readByteInt# ba# (i# +# 1#)
        , 1# <- b1# >=# 0x80#
        , 1# <- b1# <=# 0x9F#
        , 1# <- isContByte# (readByteInt# ba# (i# +# 2#)) =
            validateUtf8Loop# ba# end# (i# +# 3#)
        | 1# <- b0# >=# 0xE1#
        , 1# <- b0# <=# 0xEC#
        , 1# <- (i# +# 2#) <# end#
        , 1# <- isContByte# (readByteInt# ba# (i# +# 1#))
        , 1# <- isContByte# (readByteInt# ba# (i# +# 2#)) =
            validateUtf8Loop# ba# end# (i# +# 3#)
        | 1# <- b0# >=# 0xEE#
        , 1# <- b0# <=# 0xEF#
        , 1# <- (i# +# 2#) <# end#
        , 1# <- isContByte# (readByteInt# ba# (i# +# 1#))
        , 1# <- isContByte# (readByteInt# ba# (i# +# 2#)) =
            validateUtf8Loop# ba# end# (i# +# 3#)
        | 1# <- b0# ==# 0xF0#
        , 1# <- (i# +# 3#) <# end#
        , b1# <- readByteInt# ba# (i# +# 1#)
        , 1# <- b1# >=# 0x90#
        , 1# <- b1# <=# 0xBF#
        , 1# <- isContByte# (readByteInt# ba# (i# +# 2#))
        , 1# <- isContByte# (readByteInt# ba# (i# +# 3#)) =
            validateUtf8Loop# ba# end# (i# +# 4#)
        | 1# <- b0# >=# 0xF1#
        , 1# <- b0# <=# 0xF3#
        , 1# <- (i# +# 3#) <# end#
        , 1# <- isContByte# (readByteInt# ba# (i# +# 1#))
        , 1# <- isContByte# (readByteInt# ba# (i# +# 2#))
        , 1# <- isContByte# (readByteInt# ba# (i# +# 3#)) =
            validateUtf8Loop# ba# end# (i# +# 4#)
        | 1# <- b0# ==# 0xF4#
        , 1# <- (i# +# 3#) <# end#
        , b1# <- readByteInt# ba# (i# +# 1#)
        , 1# <- b1# >=# 0x80#
        , 1# <- b1# <=# 0x8F#
        , 1# <- isContByte# (readByteInt# ba# (i# +# 2#))
        , 1# <- isContByte# (readByteInt# ba# (i# +# 3#)) =
            validateUtf8Loop# ba# end# (i# +# 4#)
        | otherwise = False

-- | Validate a 'ByteSlice' against RFC 3629 UTF-8 rules without copying bytes.
validateUtf8 :: ByteSlice n -> Maybe (Utf8Text n)
validateUtf8 bs@(UnsafeMkByteSlice off# len# ba#) =
    case validateUtf8Loop# ba# (off# +# len#) off# of
        True -> Just (UnsafeMkUtf8Text bs)
        False -> Nothing

encodeCharUtf8 :: Char -> [Word8]
encodeCharUtf8 c =
    let cp = ord c
     in if cp <= 0x7F
            then [fromIntegral cp]
            else
                if cp <= 0x7FF
                    then
                        [ fromIntegral (0xC0 .|. shiftR cp 6)
                        , fromIntegral (0x80 .|. (cp .&. 0x3F))
                        ]
                    else
                        if cp >= 0xD800 && cp <= 0xDFFF
                            then [0xEF, 0xBF, 0xBD]
                            else
                                if cp <= 0xFFFF
                                    then
                                        [ fromIntegral (0xE0 .|. shiftR cp 12)
                                        , fromIntegral (0x80 .|. (shiftR cp 6 .&. 0x3F))
                                        , fromIntegral (0x80 .|. (cp .&. 0x3F))
                                        ]
                                    else
                                        [ fromIntegral (0xF0 .|. shiftR cp 18)
                                        , fromIntegral (0x80 .|. (shiftR cp 12 .&. 0x3F))
                                        , fromIntegral (0x80 .|. (shiftR cp 6 .&. 0x3F))
                                        , fromIntegral (0x80 .|. (cp .&. 0x3F))
                                        ]

{- | Encode a Haskell 'String' into a byte-length-indexed 'SomeUtf8Text'.
Surrogate code points (@U+D800..U+DFFF@) are replaced by @U+FFFD@.
-}
fromStringUtf8 :: String -> SomeUtf8Text
fromStringUtf8 s =
    case fromWord8List (concatMap encodeCharUtf8 s) of
        Pair n bs -> Pair n (UnsafeMkUtf8Text bs)

allAsciiChars :: String -> Bool
allAsciiChars [] = True
allAsciiChars (c : cs) = ord c < 0x80 && allAsciiChars cs

-- | Build a validated ASCII 'Utf8Text' of exact byte length @n@.
fromAsciiExactUtf8 :: foreach (n :: Nat) -> String -> Maybe (Utf8Text n)
fromAsciiExactUtf8 n s
    | allAsciiChars s =
        case fromWord8ListExact n (map (fromIntegral . ord) s) of
            Just bs -> Just (UnsafeMkUtf8Text bs)
            Nothing -> Nothing
    | otherwise = Nothing

charLengthLoop# :: ByteArray# -> Int# -> Int# -> Int# -> Int#
charLengthLoop# ba# end# i# acc#
    | 1# <- i# >=# end# = acc#
    | otherwise =
        let b# = readByteInt# ba# i#
            inc# = case isContByte# b# of
                1# -> 0#
                _ -> 1#
         in charLengthLoop# ba# end# (i# +# 1#) (acc# +# inc#)

-- | Count the number of Unicode scalar values in a validated 'Utf8Text'.
charLengthUtf8 :: Utf8Text n -> Int
charLengthUtf8 (UnsafeMkUtf8Text (UnsafeMkByteSlice off# len# ba#)) =
    I# (charLengthLoop# ba# (off# +# len#) off# 0#)

isAsciiLoop# :: ByteArray# -> Int# -> Int# -> Bool
isAsciiLoop# ba# end# i#
    | 1# <- i# >=# end# = True
    | 1# <- readByteInt# ba# i# <# 0x80# = isAsciiLoop# ba# end# (i# +# 1#)
    | otherwise = False

-- | Return 'True' when every byte in the text is 7-bit ASCII (@< 0x80@).
isAsciiUtf8 :: Utf8Text n -> Bool
isAsciiUtf8 (UnsafeMkUtf8Text (UnsafeMkByteSlice off# len# ba#)) =
    isAsciiLoop# ba# (off# +# len#) off#

foldlCharsLoop# :: forall b. (b -> Char -> b) -> ByteArray# -> Int# -> Int# -> b -> b
foldlCharsLoop# f ba# end# i# !acc
    | 1# <- i# >=# end# = acc
    | otherwise = decodeAt# (readByteInt# ba# i#)
  where
    decodeAt# :: Int# -> b
    decodeAt# b0#
        | 1# <- b0# <# 0x80# =
            foldlCharsLoop# f ba# end# (i# +# 1#) (f acc (C# (chr# b0#)))
        | 1# <- b0# <# 0xE0# =
            let b1# = readByteInt# ba# (i# +# 1#)
                cp# = orI# (uncheckedIShiftL# (andI# b0# 0x1F#) 6#) (andI# b1# 0x3F#)
             in foldlCharsLoop# f ba# end# (i# +# 2#) (f acc (C# (chr# cp#)))
        | 1# <- b0# <# 0xF0# =
            let b1# = readByteInt# ba# (i# +# 1#)
                b2# = readByteInt# ba# (i# +# 2#)
                cp# =
                    orI#
                        (uncheckedIShiftL# (andI# b0# 0x0F#) 12#)
                        (orI# (uncheckedIShiftL# (andI# b1# 0x3F#) 6#) (andI# b2# 0x3F#))
             in foldlCharsLoop# f ba# end# (i# +# 3#) (f acc (C# (chr# cp#)))
        | otherwise =
            let b1# = readByteInt# ba# (i# +# 1#)
                b2# = readByteInt# ba# (i# +# 2#)
                b3# = readByteInt# ba# (i# +# 3#)
                cp# =
                    orI#
                        (uncheckedIShiftL# (andI# b0# 0x07#) 18#)
                        ( orI#
                            (uncheckedIShiftL# (andI# b1# 0x3F#) 12#)
                            (orI# (uncheckedIShiftL# (andI# b2# 0x3F#) 6#) (andI# b3# 0x3F#))
                        )
             in foldlCharsLoop# f ba# end# (i# +# 4#) (f acc (C# (chr# cp#)))

-- | Strict left fold over the decoded Unicode scalar values of a 'Utf8Text'.
foldlCharsUtf8 :: (b -> Char -> b) -> b -> Utf8Text n -> b
foldlCharsUtf8 f z (UnsafeMkUtf8Text (UnsafeMkByteSlice off# len# ba#)) =
    foldlCharsLoop# f ba# (off# +# len#) off# z

-- | Decode a validated 'Utf8Text' into a Haskell 'String'.
toStringUtf8 :: Utf8Text n -> String
toStringUtf8 txt = reverse (foldlCharsUtf8 (\acc c -> c : acc) [] txt)

-- | Concatenate two validated UTF-8 texts, tracking exact byte length @plus m n@.
appendUtf8 :: Utf8Text m -> Utf8Text n -> Utf8Text (plus m n)
appendUtf8 (UnsafeMkUtf8Text a) (UnsafeMkUtf8Text b) =
    UnsafeMkUtf8Text (appendBytes a b)
{-# INLINE appendUtf8 #-}

-- | Native equality on same-length UTF-8 texts via @compareByteArrays#@.
eqUtf8 :: Utf8Text n -> Utf8Text n -> Bool
eqUtf8 (UnsafeMkUtf8Text a) (UnsafeMkUtf8Text b) = eqBytes a b
{-# INLINE eqUtf8 #-}

-- | Native lexicographical Unicode code-point ordering via @compareByteArrays#@.
compareUtf8 :: Utf8Text n -> Utf8Text n -> Ordering
compareUtf8 (UnsafeMkUtf8Text a) (UnsafeMkUtf8Text b) = compareBytes a b
{-# INLINE compareUtf8 #-}

{- | Check whether @pref@ is a prefix of @full@ in O(m) with zero allocation
via @compareByteArrays#@.
-}
isPrefixOfUtf8 :: Utf8Text m -> Utf8Text n -> Bool
isPrefixOfUtf8
    (UnsafeMkUtf8Text (UnsafeMkByteSlice off1# len1# ba1#))
    (UnsafeMkUtf8Text (UnsafeMkByteSlice off2# len2# ba2#)) =
        case len1# <=# len2# of
            1# -> case compareByteArrays# ba1# off1# ba2# off2# len1# of
                0# -> True
                _ -> False
            _ -> False
{-# INLINE isPrefixOfUtf8 #-}

-- | Compute a 64-bit FNV-1a hash over the UTF-8 bytes.
hashUtf8 :: Utf8Text n -> Word
hashUtf8 (UnsafeMkUtf8Text bs) = hashBytes bs
{-# INLINE hashUtf8 #-}
