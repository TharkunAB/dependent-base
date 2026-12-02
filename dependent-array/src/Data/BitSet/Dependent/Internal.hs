{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Trusted primop core for domain-indexed bit-packed sets ('BitSet') and
linear mutable bitsets ('MBitSet') backed by 'ByteArray#' and
'MutableByteArray#', with word-at-a-time bitwise set algebra, hardware
'popCnt#', zero runtime bounds checks, and zero-copy 'freezeMBitSet'.
-}
module Data.BitSet.Dependent.Internal (
    -- * Bitset types
    BitSet (..),
    MBitSet (..),
    mkBitIx,
    capacityBitSet,

    -- * Immutable bitset queries and constructors
    emptyBitSet,
    fullBitSet,
    testBitSetIx,
    testBitSet,
    testBitSetAt,
    popCountBitSet,
    nullBitSet,
    eqBitSet,
    isSubsetBitSet,
    toIxListBitSet,

    -- * Bulk word-at-a-time set algebra
    unionBitSet,
    interBitSet,
    diffBitSet,
    xorBitSet,
    complementBitSet,

    -- * Linear mutable bitset primitives
    allocMBitSet,
    thawBitSet,
    freezeMBitSet,
    readMBitIx,
    readMBit,
    setMBitIx,
    setMBit,
    clearMBitIx,
    clearMBit,
    toggleMBitIx,
    writeMBitIx,
) where

import Data.Array.Dependent.Internal (Ix (..), finToIx, ltToIx, natToInt#)
import Data.Fin.Dependent (Fin)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (LTNat, Nat)
import Foreign.Storable (sizeOf)
import GHC.Exts (
    ByteArray#,
    Int (..),
    Int#,
    MutableByteArray#,
    RealWorld,
    State#,
    Word,
    Word#,
    and#,
    copyByteArray#,
    eqWord#,
    indexWordArray#,
    minusWord#,
    neWord#,
    newByteArray#,
    not#,
    or#,
    popCnt#,
    quotInt#,
    readWordArray#,
    remInt#,
    runRW#,
    uncheckedShiftL#,
    unsafeFreezeByteArray#,
    word2Int#,
    writeWordArray#,
    xor#,
    (*#),
    (+#),
    (-#),
    (<#),
    (==#),
    (>=#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Bool (..), Eq (..), Maybe (..), otherwise, ($))

{- Note [Canonical trailing-zero bitset invariant]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A @BitSet n@ stores @n@ bits packed densely into @wordsForBits# n#@ machine
words inside a flat @ByteArray#@, paired with the unboxed domain size @n#@.

All bits at positions @>= n#@ in the final machine word are always zero.
This invariant guarantees that:
- 'popCountBitSet' sums 'popCnt#' across every word without masking;
- 'eqBitSet', 'nullBitSet', and 'isSubsetBitSet' compare full words directly;
- 'unionBitSet', 'interBitSet', 'diffBitSet', and 'xorBitSet' preserve zero
  trailing bits automatically without per-operation masking.

Only 'fullBitSet' and 'complementBitSet' apply 'lastWordMask#' to the final
word when @n# > 0#@.
-}

-- | Immutable domain-indexed bitset holding elements in @0 .. n-1@.
type role BitSet nominal
data BitSet (n :: Nat) = UnsafeMkBitSet !Int# !ByteArray#

instance Eq (BitSet n) where
    (==) = eqBitSet

-- | Linearly owned mutable bitset holding elements in @0 .. n-1@.
type role MBitSet nominal
data MBitSet (n :: Nat) = UnsafeMkMBitSet !Int# !(MutableByteArray# RealWorld)

wordSizeBytes# :: () -> Int#
wordSizeBytes# () = case sizeOf (0 :: Word) of
    I# sz# -> sz#
{-# INLINE wordSizeBytes# #-}

wordBits# :: () -> Int#
wordBits# () = wordSizeBytes# () *# 8#
{-# INLINE wordBits# #-}

wordsForBits# :: Int# -> Int#
wordsForBits# n#
    | 1# <- n# ==# 0# = 0#
    | otherwise = quotInt# (n# -# 1#) (wordBits# ()) +# 1#
{-# INLINE wordsForBits# #-}

lastWordMask# :: Int# -> Word#
lastWordMask# n# =
    let rem# = remInt# n# (wordBits# ())
     in case rem# ==# 0# of
            1# -> not# 0##
            _ -> minusWord# (uncheckedShiftL# 1## rem#) 1##
{-# INLINE lastWordMask# #-}

bitMask# :: Int# -> Word#
bitMask# bitIdx# = uncheckedShiftL# 1## bitIdx#
{-# INLINE bitMask# #-}

-- | Validate a runtime 'Int' against a bitset's domain size @n@.
mkBitIx :: Int -> BitSet n -> Maybe (Ix n)
mkBitIx (I# i#) (UnsafeMkBitSet n# _) =
    case i# >=# 0# of
        1# -> case i# <# n# of
            1# -> Just (UnsafeMkIx i#)
            _ -> Nothing
        _ -> Nothing
{-# INLINE mkBitIx #-}

-- | Return the bitset's domain size @n@ as a runtime 'Int'.
capacityBitSet :: BitSet n -> Int
capacityBitSet (UnsafeMkBitSet n# _) = I# n#
{-# INLINE capacityBitSet #-}

zeroWordsLoop# :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
zeroWordsLoop# mba# numWords# w# s
    | 1# <- w# <# numWords# =
        case writeWordArray# mba# w# 0## s of
            s' -> zeroWordsLoop# mba# numWords# (w# +# 1#) s'
    | otherwise = s

fillFullWordsLoop# :: MutableByteArray# RealWorld -> Int# -> Word# -> Int# -> State# RealWorld -> State# RealWorld
fillFullWordsLoop# mba# numWords# lastMask# w# s
    | 1# <- w# <# (numWords# -# 1#) =
        case writeWordArray# mba# w# (not# 0##) s of
            s' -> fillFullWordsLoop# mba# numWords# lastMask# (w# +# 1#) s'
    | 1# <- w# <# numWords# = writeWordArray# mba# w# lastMask# s
    | otherwise = s

-- | Allocate an empty bitset over @0 .. n-1@.
emptyBitSet :: foreach (n :: Nat) -> BitSet n
emptyBitSet n =
    let n# = natToInt# n
        numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
     in runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, mba# #) ->
                    case zeroWordsLoop# mba# numWords# 0# s1 of
                        s2 -> case unsafeFreezeByteArray# mba# s2 of
                            (# _, ba# #) -> UnsafeMkBitSet n# ba#

-- | Allocate a full bitset containing every index in @0 .. n-1@.
fullBitSet :: foreach (n :: Nat) -> BitSet n
fullBitSet n =
    let n# = natToInt# n
        numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
     in runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, mba# #) ->
                    case fillFullWordsLoop# mba# numWords# (lastWordMask# n#) 0# s1 of
                        s2 -> case unsafeFreezeByteArray# mba# s2 of
                            (# _, ba# #) -> UnsafeMkBitSet n# ba#

-- | Test membership of a verified machine-word index in O(1) without bounds checks.
testBitSetIx :: Ix n -> BitSet n -> Bool
testBitSetIx (UnsafeMkIx i#) (UnsafeMkBitSet _ ba#) =
    let w# = quotInt# i# (wordBits# ())
        b# = remInt# i# (wordBits# ())
        word# = indexWordArray# ba# w#
     in case neWord# (and# word# (bitMask# b#)) 0## of
            1# -> True
            _ -> False
{-# INLINE testBitSetIx #-}

-- | Test membership of a 'Fin' index in O(1) without bounds checks.
testBitSet :: Fin n -> BitSet n -> Bool
testBitSet i = testBitSetIx (finToIx i)
{-# INLINE testBitSet #-}

-- | Test membership at a Peano position @i@ proved strictly below @n@.
testBitSetAt :: forall {n :: Nat}. foreach (i :: Nat) -> LTNat i n -> BitSet n -> Bool
testBitSetAt i lt = testBitSetIx (ltToIx i lt)
{-# INLINE testBitSetAt #-}

popCountWordsLoop# :: ByteArray# -> Int# -> Int# -> Int# -> Int#
popCountWordsLoop# ba# numWords# w# acc#
    | 1# <- w# <# numWords# =
        let c# = word2Int# (popCnt# (indexWordArray# ba# w#))
         in popCountWordsLoop# ba# numWords# (w# +# 1#) (acc# +# c#)
    | otherwise = acc#

-- | Count the number of set bits using hardware 'popCnt#' over machine words.
popCountBitSet :: BitSet n -> Int
popCountBitSet (UnsafeMkBitSet n# ba#) =
    I# (popCountWordsLoop# ba# (wordsForBits# n#) 0# 0#)

nullWordsLoop# :: ByteArray# -> Int# -> Int# -> Bool
nullWordsLoop# ba# numWords# w#
    | 1# <- w# <# numWords# =
        case eqWord# (indexWordArray# ba# w#) 0## of
            1# -> nullWordsLoop# ba# numWords# (w# +# 1#)
            _ -> False
    | otherwise = True

-- | Return 'True' when no bits are set.
nullBitSet :: BitSet n -> Bool
nullBitSet (UnsafeMkBitSet n# ba#) = nullWordsLoop# ba# (wordsForBits# n#) 0#

eqWordsLoop# :: ByteArray# -> ByteArray# -> Int# -> Int# -> Bool
eqWordsLoop# ba1# ba2# numWords# w#
    | 1# <- w# <# numWords# =
        case eqWord# (indexWordArray# ba1# w#) (indexWordArray# ba2# w#) of
            1# -> eqWordsLoop# ba1# ba2# numWords# (w# +# 1#)
            _ -> False
    | otherwise = True

-- | Word-at-a-time equality of two same-domain bitsets.
eqBitSet :: BitSet n -> BitSet n -> Bool
eqBitSet (UnsafeMkBitSet n# ba1#) (UnsafeMkBitSet _ ba2#) =
    eqWordsLoop# ba1# ba2# (wordsForBits# n#) 0#

subsetWordsLoop# :: ByteArray# -> ByteArray# -> Int# -> Int# -> Bool
subsetWordsLoop# ba1# ba2# numWords# w#
    | 1# <- w# <# numWords# =
        let w1# = indexWordArray# ba1# w#
            w2# = indexWordArray# ba2# w#
         in case eqWord# (and# w1# w2#) w1# of
                1# -> subsetWordsLoop# ba1# ba2# numWords# (w# +# 1#)
                _ -> False
    | otherwise = True

-- | Return 'True' when every bit set in the first bitset is also set in the second.
isSubsetBitSet :: BitSet n -> BitSet n -> Bool
isSubsetBitSet (UnsafeMkBitSet n# ba1#) (UnsafeMkBitSet _ ba2#) =
    subsetWordsLoop# ba1# ba2# (wordsForBits# n#) 0#

-- | Enumerate all set indices in ascending order as verified 'Ix' values.
toIxListBitSet :: forall (n :: Nat). BitSet n -> [Ix n]
toIxListBitSet bs@(UnsafeMkBitSet n# _) = go (n# -# 1#) []
  where
    go :: Int# -> [Ix n] -> [Ix n]
    go i# acc
        | 1# <- i# <# 0# = acc
        | otherwise =
            let ix = UnsafeMkIx i#
             in case testBitSetIx ix bs of
                    True -> go (i# -# 1#) (ix : acc)
                    False -> go (i# -# 1#) acc

unionWordsLoop# :: ByteArray# -> ByteArray# -> MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
unionWordsLoop# ba1# ba2# dst# numWords# w# s
    | 1# <- w# <# numWords# =
        let v# = or# (indexWordArray# ba1# w#) (indexWordArray# ba2# w#)
         in case writeWordArray# dst# w# v# s of
                s' -> unionWordsLoop# ba1# ba2# dst# numWords# (w# +# 1#) s'
    | otherwise = s

-- | Word-at-a-time set union of two same-domain bitsets.
unionBitSet :: BitSet n -> BitSet n -> BitSet n
unionBitSet (UnsafeMkBitSet n# ba1#) (UnsafeMkBitSet _ ba2#) =
    let numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
     in runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, dst# #) ->
                    case unionWordsLoop# ba1# ba2# dst# numWords# 0# s1 of
                        s2 -> case unsafeFreezeByteArray# dst# s2 of
                            (# _, ba# #) -> UnsafeMkBitSet n# ba#

interWordsLoop# :: ByteArray# -> ByteArray# -> MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
interWordsLoop# ba1# ba2# dst# numWords# w# s
    | 1# <- w# <# numWords# =
        let v# = and# (indexWordArray# ba1# w#) (indexWordArray# ba2# w#)
         in case writeWordArray# dst# w# v# s of
                s' -> interWordsLoop# ba1# ba2# dst# numWords# (w# +# 1#) s'
    | otherwise = s

-- | Word-at-a-time set intersection of two same-domain bitsets.
interBitSet :: BitSet n -> BitSet n -> BitSet n
interBitSet (UnsafeMkBitSet n# ba1#) (UnsafeMkBitSet _ ba2#) =
    let numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
     in runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, dst# #) ->
                    case interWordsLoop# ba1# ba2# dst# numWords# 0# s1 of
                        s2 -> case unsafeFreezeByteArray# dst# s2 of
                            (# _, ba# #) -> UnsafeMkBitSet n# ba#

diffWordsLoop# :: ByteArray# -> ByteArray# -> MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
diffWordsLoop# ba1# ba2# dst# numWords# w# s
    | 1# <- w# <# numWords# =
        let v# = and# (indexWordArray# ba1# w#) (not# (indexWordArray# ba2# w#))
         in case writeWordArray# dst# w# v# s of
                s' -> diffWordsLoop# ba1# ba2# dst# numWords# (w# +# 1#) s'
    | otherwise = s

-- | Word-at-a-time set difference (@a \\ b@) of two same-domain bitsets.
diffBitSet :: BitSet n -> BitSet n -> BitSet n
diffBitSet (UnsafeMkBitSet n# ba1#) (UnsafeMkBitSet _ ba2#) =
    let numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
     in runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, dst# #) ->
                    case diffWordsLoop# ba1# ba2# dst# numWords# 0# s1 of
                        s2 -> case unsafeFreezeByteArray# dst# s2 of
                            (# _, ba# #) -> UnsafeMkBitSet n# ba#

xorWordsLoop# :: ByteArray# -> ByteArray# -> MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
xorWordsLoop# ba1# ba2# dst# numWords# w# s
    | 1# <- w# <# numWords# =
        let v# = xor# (indexWordArray# ba1# w#) (indexWordArray# ba2# w#)
         in case writeWordArray# dst# w# v# s of
                s' -> xorWordsLoop# ba1# ba2# dst# numWords# (w# +# 1#) s'
    | otherwise = s

-- | Word-at-a-time symmetric difference of two same-domain bitsets.
xorBitSet :: BitSet n -> BitSet n -> BitSet n
xorBitSet (UnsafeMkBitSet n# ba1#) (UnsafeMkBitSet _ ba2#) =
    let numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
     in runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, dst# #) ->
                    case xorWordsLoop# ba1# ba2# dst# numWords# 0# s1 of
                        s2 -> case unsafeFreezeByteArray# dst# s2 of
                            (# _, ba# #) -> UnsafeMkBitSet n# ba#

compWordsLoop# :: ByteArray# -> MutableByteArray# RealWorld -> Int# -> Word# -> Int# -> State# RealWorld -> State# RealWorld
compWordsLoop# src# dst# numWords# lastMask# w# s
    | 1# <- w# <# (numWords# -# 1#) =
        let v# = not# (indexWordArray# src# w#)
         in case writeWordArray# dst# w# v# s of
                s' -> compWordsLoop# src# dst# numWords# lastMask# (w# +# 1#) s'
    | 1# <- w# <# numWords# =
        let v# = and# (not# (indexWordArray# src# w#)) lastMask#
         in writeWordArray# dst# w# v# s
    | otherwise = s

-- | Word-at-a-time complement within domain @0 .. n-1@, masking unused top bits.
complementBitSet :: BitSet n -> BitSet n
complementBitSet (UnsafeMkBitSet n# src#) =
    let numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
     in runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, dst# #) ->
                    case compWordsLoop# src# dst# numWords# (lastWordMask# n#) 0# s1 of
                        s2 -> case unsafeFreezeByteArray# dst# s2 of
                            (# _, ba# #) -> UnsafeMkBitSet n# ba#

-- | Allocate an empty linearly owned mutable bitset over @0 .. n-1@.
allocMBitSet ::
    forall r.
    foreach (n :: Nat) ->
    (MBitSet n %1 -> Ur r) %1 ->
    r
allocMBitSet n k =
    let n# = natToInt# n
        numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
        !mbs = runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, mba# #) ->
                    case zeroWordsLoop# mba# numWords# 0# s1 of
                        _ -> UnsafeMkMBitSet n# mba#
     in case k mbs of
            Ur res -> res
{-# INLINE allocMBitSet #-}

-- | Copy an immutable bitset into a fresh linearly owned mutable bitset.
thawBitSet ::
    forall {n :: Nat} r.
    BitSet n ->
    (MBitSet n %1 -> Ur r) %1 ->
    r
thawBitSet (UnsafeMkBitSet n# ba#) k =
    let numWords# = wordsForBits# n#
        bytes# = numWords# *# wordSizeBytes# ()
        !mbs = runRW# $ \s0 ->
            case newByteArray# bytes# s0 of
                (# s1, mba# #) ->
                    case copyByteArray# ba# 0# mba# 0# bytes# s1 of
                        _ -> UnsafeMkMBitSet n# mba#
     in case k mbs of
            Ur res -> res
{-# INLINE thawBitSet #-}

-- | Consume a linear mutable bitset and freeze it in O(1) without copying.
freezeMBitSet :: MBitSet n %1 -> Ur (BitSet n)
freezeMBitSet = unsafeCoerce freezeMBitSetUnrestricted
{-# INLINE freezeMBitSet #-}

freezeMBitSetUnrestricted :: MBitSet n -> Ur (BitSet n)
freezeMBitSetUnrestricted (UnsafeMkMBitSet n# mba#) =
    runRW# $ \s ->
        case unsafeFreezeByteArray# mba# s of
            (# _, ba# #) -> Ur (UnsafeMkBitSet n# ba#)
{-# INLINE freezeMBitSetUnrestricted #-}

-- | Read one bit from a linear mutable bitset at a verified machine-word index.
readMBitIx :: Ix n -> MBitSet n %1 -> (Ur Bool, MBitSet n)
readMBitIx i = unsafeCoerce (readMBitIxUnrestricted i)
{-# INLINE readMBitIx #-}

readMBitIxUnrestricted :: Ix n -> MBitSet n -> (Ur Bool, MBitSet n)
readMBitIxUnrestricted (UnsafeMkIx i#) (UnsafeMkMBitSet n# mba#) =
    let w# = quotInt# i# (wordBits# ())
        b# = remInt# i# (wordBits# ())
     in runRW# $ \s ->
            case readWordArray# mba# w# s of
                (# _, word# #) ->
                    let bitVal = case neWord# (and# word# (bitMask# b#)) 0## of
                            1# -> True
                            _ -> False
                     in (Ur bitVal, UnsafeMkMBitSet n# mba#)
{-# INLINE readMBitIxUnrestricted #-}

-- | Read one bit from a linear mutable bitset at a 'Fin' position.
readMBit :: Fin n -> MBitSet n %1 -> (Ur Bool, MBitSet n)
readMBit i = readMBitIx (finToIx i)
{-# INLINE readMBit #-}

-- | Set one bit in-place at a verified machine-word index.
setMBitIx :: Ix n -> MBitSet n %1 -> MBitSet n
setMBitIx i = unsafeCoerce (setMBitIxUnrestricted i)
{-# INLINE setMBitIx #-}

setMBitIxUnrestricted :: Ix n -> MBitSet n -> MBitSet n
setMBitIxUnrestricted (UnsafeMkIx i#) (UnsafeMkMBitSet n# mba#) =
    let w# = quotInt# i# (wordBits# ())
        b# = remInt# i# (wordBits# ())
     in runRW# $ \s ->
            case readWordArray# mba# w# s of
                (# s1, word# #) ->
                    case writeWordArray# mba# w# (or# word# (bitMask# b#)) s1 of
                        _ -> UnsafeMkMBitSet n# mba#
{-# INLINE setMBitIxUnrestricted #-}

-- | Set one bit in-place at a 'Fin' position.
setMBit :: Fin n -> MBitSet n %1 -> MBitSet n
setMBit i = setMBitIx (finToIx i)
{-# INLINE setMBit #-}

-- | Clear one bit in-place at a verified machine-word index.
clearMBitIx :: Ix n -> MBitSet n %1 -> MBitSet n
clearMBitIx i = unsafeCoerce (clearMBitIxUnrestricted i)
{-# INLINE clearMBitIx #-}

clearMBitIxUnrestricted :: Ix n -> MBitSet n -> MBitSet n
clearMBitIxUnrestricted (UnsafeMkIx i#) (UnsafeMkMBitSet n# mba#) =
    let w# = quotInt# i# (wordBits# ())
        b# = remInt# i# (wordBits# ())
     in runRW# $ \s ->
            case readWordArray# mba# w# s of
                (# s1, word# #) ->
                    case writeWordArray# mba# w# (and# word# (not# (bitMask# b#))) s1 of
                        _ -> UnsafeMkMBitSet n# mba#
{-# INLINE clearMBitIxUnrestricted #-}

-- | Clear one bit in-place at a 'Fin' position.
clearMBit :: Fin n -> MBitSet n %1 -> MBitSet n
clearMBit i = clearMBitIx (finToIx i)
{-# INLINE clearMBit #-}

-- | Toggle one bit in-place at a verified machine-word index.
toggleMBitIx :: Ix n -> MBitSet n %1 -> MBitSet n
toggleMBitIx i = unsafeCoerce (toggleMBitIxUnrestricted i)
{-# INLINE toggleMBitIx #-}

toggleMBitIxUnrestricted :: Ix n -> MBitSet n -> MBitSet n
toggleMBitIxUnrestricted (UnsafeMkIx i#) (UnsafeMkMBitSet n# mba#) =
    let w# = quotInt# i# (wordBits# ())
        b# = remInt# i# (wordBits# ())
     in runRW# $ \s ->
            case readWordArray# mba# w# s of
                (# s1, word# #) ->
                    case writeWordArray# mba# w# (xor# word# (bitMask# b#)) s1 of
                        _ -> UnsafeMkMBitSet n# mba#
{-# INLINE toggleMBitIxUnrestricted #-}

-- | Write a boolean value to one bit in-place at a verified machine-word index.
writeMBitIx :: Ix n -> Bool -> MBitSet n %1 -> MBitSet n
writeMBitIx i True mbs = setMBitIx i mbs
writeMBitIx i False mbs = clearMBitIx i mbs
{-# INLINE writeMBitIx #-}
