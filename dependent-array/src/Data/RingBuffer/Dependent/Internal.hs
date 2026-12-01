{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Trusted primop core for positive-capacity-indexed linear circular ring
buffers ('RingBuffer') backed by a fixed-size 'MutableArray#', supporting
O(1) double-ended push/pop, overwriting push, logical indexing, and
leak-free slot clearing without reallocation.
-}
module Data.RingBuffer.Dependent.Internal (
    RingBuffer (..),
    allocRing,
    capacityRing,
    lengthRing,
    isEmptyRing,
    isFullRing,
    pushBackRing,
    pushFrontRing,
    pushOverwriteRing,
    popFrontRing,
    popBackRing,
    peekFrontRing,
    peekBackRing,
    indexRing,
    clearRing,
    toListRing,
    consumeRing,
) where

import Data.Array.Dependent.Internal (natToInt#)
import Data.Linear.Dependent (LPair (..), Ur (..))
import Data.Nat.Dependent (LTNat, Nat (..))
import GHC.Exts (
    Int (..),
    Int#,
    MutableArray#,
    RealWorld,
    State#,
    newArray#,
    readArray#,
    runRW#,
    writeArray#,
    (+#),
    (-#),
    (<#),
    (==#),
    (>=#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Bool (..), Maybe (..), error, otherwise, ($))

{- Note [Linear circular ring buffer invariants]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A @RingBuffer cap a@ carries:
- @cap# :: Int#@ with @cap# == natToInt# cap@ and @cap# > 0#@ (guaranteed
  at allocation by the static witness @LTNat Zero cap@);
- @head# :: Int#@ with @0# <= head# < cap#@;
- @len# :: Int#@ with @0# <= len# <= cap#@;
- @marr# :: MutableArray# RealWorld a@ of exact length @cap#@.

Logical element @k@ (@0 <= k < len#@) resides at physical slot
@addMod# head# k cap#@. Every slot outside the active range holds
'emptyRingSlot', so popped or cleared elements are immediately eligible for
garbage collection. Linear ownership ensures exclusive access to @marr#@
without runtime locking or copying.
-}

-- | Linearly owned fixed-capacity circular ring buffer of positive capacity @cap@.
data RingBuffer (cap :: Nat) a
    = UnsafeMkRingBuffer !Int# !Int# !Int# !(MutableArray# RealWorld a)

emptyRingSlot :: a
emptyRingSlot = error "Data.RingBuffer.Dependent: accessed empty ring buffer slot"
{-# NOINLINE emptyRingSlot #-}

nextIdx# :: Int# -> Int# -> Int#
nextIdx# idx# cap# =
    let n# = idx# +# 1#
     in case n# ==# cap# of
            1# -> 0#
            _ -> n#
{-# INLINE nextIdx# #-}

prevIdx# :: Int# -> Int# -> Int#
prevIdx# idx# cap# =
    case idx# ==# 0# of
        1# -> cap# -# 1#
        _ -> idx# -# 1#
{-# INLINE prevIdx# #-}

addMod# :: Int# -> Int# -> Int# -> Int#
addMod# idx# off# cap# =
    let s# = idx# +# off#
     in case s# >=# cap# of
            1# -> s# -# cap#
            _ -> s#
{-# INLINE addMod# #-}

-- | Allocate an empty linear ring buffer of statically positive capacity @cap@.
allocRing ::
    forall a r.
    foreach (cap :: Nat) ->
    LTNat Zero cap ->
    (RingBuffer cap a %1 -> Ur r) %1 ->
    r
allocRing cap _ k =
    let cap# = natToInt# cap
        !rb = runRW# $ \s0 ->
            case newArray# cap# emptyRingSlot s0 of
                (# _, marr# #) -> UnsafeMkRingBuffer cap# 0# 0# marr#
     in case k rb of
            Ur res -> res
{-# INLINE allocRing #-}

-- | Read the static capacity as a runtime 'Int'.
capacityRing :: RingBuffer cap a %1 -> LPair (Ur Int) (RingBuffer cap a)
capacityRing = unsafeCoerce capacityRingUnrestricted
{-# INLINE capacityRing #-}

capacityRingUnrestricted :: RingBuffer cap a -> LPair (Ur Int) (RingBuffer cap a)
capacityRingUnrestricted rb@(UnsafeMkRingBuffer cap# _ _ _) = LPair (Ur (I# cap#)) rb
{-# INLINE capacityRingUnrestricted #-}

-- | Read the current number of stored elements in O(1).
lengthRing :: RingBuffer cap a %1 -> LPair (Ur Int) (RingBuffer cap a)
lengthRing = unsafeCoerce lengthRingUnrestricted
{-# INLINE lengthRing #-}

lengthRingUnrestricted :: RingBuffer cap a -> LPair (Ur Int) (RingBuffer cap a)
lengthRingUnrestricted rb@(UnsafeMkRingBuffer _ _ len# _) = LPair (Ur (I# len#)) rb
{-# INLINE lengthRingUnrestricted #-}

-- | Check whether the ring buffer is empty in O(1).
isEmptyRing :: RingBuffer cap a %1 -> LPair (Ur Bool) (RingBuffer cap a)
isEmptyRing = unsafeCoerce isEmptyRingUnrestricted
{-# INLINE isEmptyRing #-}

isEmptyRingUnrestricted :: RingBuffer cap a -> LPair (Ur Bool) (RingBuffer cap a)
isEmptyRingUnrestricted rb@(UnsafeMkRingBuffer _ _ len# _) =
    case len# ==# 0# of
        1# -> LPair (Ur True) rb
        _ -> LPair (Ur False) rb
{-# INLINE isEmptyRingUnrestricted #-}

-- | Check whether the ring buffer is full in O(1).
isFullRing :: RingBuffer cap a %1 -> LPair (Ur Bool) (RingBuffer cap a)
isFullRing = unsafeCoerce isFullRingUnrestricted
{-# INLINE isFullRing #-}

isFullRingUnrestricted :: RingBuffer cap a -> LPair (Ur Bool) (RingBuffer cap a)
isFullRingUnrestricted rb@(UnsafeMkRingBuffer cap# _ len# _) =
    case len# ==# cap# of
        1# -> LPair (Ur True) rb
        _ -> LPair (Ur False) rb
{-# INLINE isFullRingUnrestricted #-}

-- | Append an element to the back in O(1); returns 'False' when full.
pushBackRing :: a -> RingBuffer cap a %1 -> LPair (Ur Bool) (RingBuffer cap a)
pushBackRing x = unsafeCoerce (pushBackRingUnrestricted x)
{-# INLINE pushBackRing #-}

pushBackRingUnrestricted :: a -> RingBuffer cap a -> LPair (Ur Bool) (RingBuffer cap a)
pushBackRingUnrestricted x rb@(UnsafeMkRingBuffer cap# head# len# marr#) =
    case len# ==# cap# of
        1# -> LPair (Ur False) rb
        _ ->
            let slot# = addMod# head# len# cap#
             in runRW# $ \s ->
                    case writeArray# marr# slot# x s of
                        _ -> LPair (Ur True) (UnsafeMkRingBuffer cap# head# (len# +# 1#) marr#)
{-# INLINE pushBackRingUnrestricted #-}

-- | Prepend an element to the front in O(1); returns 'False' when full.
pushFrontRing :: a -> RingBuffer cap a %1 -> LPair (Ur Bool) (RingBuffer cap a)
pushFrontRing x = unsafeCoerce (pushFrontRingUnrestricted x)
{-# INLINE pushFrontRing #-}

pushFrontRingUnrestricted :: a -> RingBuffer cap a -> LPair (Ur Bool) (RingBuffer cap a)
pushFrontRingUnrestricted x rb@(UnsafeMkRingBuffer cap# head# len# marr#) =
    case len# ==# cap# of
        1# -> LPair (Ur False) rb
        _ ->
            let newHead# = prevIdx# head# cap#
             in runRW# $ \s ->
                    case writeArray# marr# newHead# x s of
                        _ -> LPair (Ur True) (UnsafeMkRingBuffer cap# newHead# (len# +# 1#) marr#)
{-# INLINE pushFrontRingUnrestricted #-}

{- | Append an element to the back in O(1), overwriting and returning the oldest
front element when the ring buffer is already full.
-}
pushOverwriteRing :: a -> RingBuffer cap a %1 -> LPair (Ur (Maybe a)) (RingBuffer cap a)
pushOverwriteRing x = unsafeCoerce (pushOverwriteRingUnrestricted x)
{-# INLINE pushOverwriteRing #-}

pushOverwriteRingUnrestricted :: a -> RingBuffer cap a -> LPair (Ur (Maybe a)) (RingBuffer cap a)
pushOverwriteRingUnrestricted x (UnsafeMkRingBuffer cap# head# len# marr#) =
    case len# ==# cap# of
        1# ->
            runRW# $ \s0 ->
                case readArray# marr# head# s0 of
                    (# s1, evicted #) ->
                        case writeArray# marr# head# x s1 of
                            _ ->
                                let newHead# = nextIdx# head# cap#
                                 in LPair (Ur (Just evicted)) (UnsafeMkRingBuffer cap# newHead# len# marr#)
        _ ->
            let slot# = addMod# head# len# cap#
             in runRW# $ \s ->
                    case writeArray# marr# slot# x s of
                        _ -> LPair (Ur Nothing) (UnsafeMkRingBuffer cap# head# (len# +# 1#) marr#)
{-# INLINE pushOverwriteRingUnrestricted #-}

-- | Remove and return the front element in O(1), clearing its backing slot.
popFrontRing :: RingBuffer cap a %1 -> LPair (Ur (Maybe a)) (RingBuffer cap a)
popFrontRing = unsafeCoerce popFrontRingUnrestricted
{-# INLINE popFrontRing #-}

popFrontRingUnrestricted :: RingBuffer cap a -> LPair (Ur (Maybe a)) (RingBuffer cap a)
popFrontRingUnrestricted rb@(UnsafeMkRingBuffer cap# head# len# marr#) =
    case len# ==# 0# of
        1# -> LPair (Ur Nothing) rb
        _ ->
            runRW# $ \s0 ->
                case readArray# marr# head# s0 of
                    (# s1, val #) ->
                        case writeArray# marr# head# emptyRingSlot s1 of
                            _ ->
                                let newHead# = nextIdx# head# cap#
                                 in LPair (Ur (Just val)) (UnsafeMkRingBuffer cap# newHead# (len# -# 1#) marr#)
{-# INLINE popFrontRingUnrestricted #-}

-- | Remove and return the back element in O(1), clearing its backing slot.
popBackRing :: RingBuffer cap a %1 -> LPair (Ur (Maybe a)) (RingBuffer cap a)
popBackRing = unsafeCoerce popBackRingUnrestricted
{-# INLINE popBackRing #-}

popBackRingUnrestricted :: RingBuffer cap a -> LPair (Ur (Maybe a)) (RingBuffer cap a)
popBackRingUnrestricted rb@(UnsafeMkRingBuffer cap# head# len# marr#) =
    case len# ==# 0# of
        1# -> LPair (Ur Nothing) rb
        _ ->
            let back# = addMod# head# (len# -# 1#) cap#
             in runRW# $ \s0 ->
                    case readArray# marr# back# s0 of
                        (# s1, val #) ->
                            case writeArray# marr# back# emptyRingSlot s1 of
                                _ -> LPair (Ur (Just val)) (UnsafeMkRingBuffer cap# head# (len# -# 1#) marr#)
{-# INLINE popBackRingUnrestricted #-}

-- | Read the front element without removing it in O(1).
peekFrontRing :: RingBuffer cap a %1 -> LPair (Ur (Maybe a)) (RingBuffer cap a)
peekFrontRing = unsafeCoerce peekFrontRingUnrestricted
{-# INLINE peekFrontRing #-}

peekFrontRingUnrestricted :: RingBuffer cap a -> LPair (Ur (Maybe a)) (RingBuffer cap a)
peekFrontRingUnrestricted rb@(UnsafeMkRingBuffer _ head# len# marr#) =
    case len# ==# 0# of
        1# -> LPair (Ur Nothing) rb
        _ ->
            runRW# $ \s ->
                case readArray# marr# head# s of
                    (# _, val #) -> LPair (Ur (Just val)) rb
{-# INLINE peekFrontRingUnrestricted #-}

-- | Read the back element without removing it in O(1).
peekBackRing :: RingBuffer cap a %1 -> LPair (Ur (Maybe a)) (RingBuffer cap a)
peekBackRing = unsafeCoerce peekBackRingUnrestricted
{-# INLINE peekBackRing #-}

peekBackRingUnrestricted :: RingBuffer cap a -> LPair (Ur (Maybe a)) (RingBuffer cap a)
peekBackRingUnrestricted rb@(UnsafeMkRingBuffer cap# head# len# marr#) =
    case len# ==# 0# of
        1# -> LPair (Ur Nothing) rb
        _ ->
            let back# = addMod# head# (len# -# 1#) cap#
             in runRW# $ \s ->
                    case readArray# marr# back# s of
                        (# _, val #) -> LPair (Ur (Just val)) rb
{-# INLINE peekBackRingUnrestricted #-}

-- | Read logical element @k@ (@0 <= k < len@) in O(1) without modifying the ring buffer.
indexRing :: Int -> RingBuffer cap a %1 -> LPair (Ur (Maybe a)) (RingBuffer cap a)
indexRing k = unsafeCoerce (indexRingUnrestricted k)
{-# INLINE indexRing #-}

indexRingUnrestricted :: Int -> RingBuffer cap a -> LPair (Ur (Maybe a)) (RingBuffer cap a)
indexRingUnrestricted (I# k#) rb@(UnsafeMkRingBuffer cap# head# len# marr#) =
    case k# >=# 0# of
        1# -> case k# <# len# of
            1# ->
                let slot# = addMod# head# k# cap#
                 in runRW# $ \s ->
                        case readArray# marr# slot# s of
                            (# _, val #) -> LPair (Ur (Just val)) rb
            _ -> LPair (Ur Nothing) rb
        _ -> LPair (Ur Nothing) rb
{-# INLINE indexRingUnrestricted #-}

clearRingLoop# ::
    MutableArray# RealWorld a ->
    Int# ->
    Int# ->
    Int# ->
    Int# ->
    State# RealWorld ->
    State# RealWorld
clearRingLoop# marr# cap# head# len# k# s
    | 1# <- k# <# len# =
        let slot# = addMod# head# k# cap#
         in case writeArray# marr# slot# emptyRingSlot s of
                s' -> clearRingLoop# marr# cap# head# len# (k# +# 1#) s'
    | otherwise = s

-- | Clear all active elements in O(len) so removed values can be garbage-collected.
clearRing :: RingBuffer cap a %1 -> RingBuffer cap a
clearRing = unsafeCoerce clearRingUnrestricted
{-# INLINE clearRing #-}

clearRingUnrestricted :: RingBuffer cap a -> RingBuffer cap a
clearRingUnrestricted (UnsafeMkRingBuffer cap# head# len# marr#) =
    runRW# $ \s ->
        case clearRingLoop# marr# cap# head# len# 0# s of
            _ -> UnsafeMkRingBuffer cap# 0# 0# marr#
{-# INLINE clearRingUnrestricted #-}

toListRingLoop# ::
    MutableArray# RealWorld a ->
    Int# ->
    Int# ->
    Int# ->
    [a] ->
    State# RealWorld ->
    (# State# RealWorld, [a] #)
toListRingLoop# marr# cap# head# k# acc s
    | 1# <- k# <# 0# = (# s, acc #)
    | otherwise =
        let slot# = addMod# head# k# cap#
         in case readArray# marr# slot# s of
                (# s1, val #) -> toListRingLoop# marr# cap# head# (k# -# 1#) (val : acc) s1

-- | Consume the linear ring buffer and return its logical elements from front to back.
toListRing :: RingBuffer cap a %1 -> Ur [a]
toListRing = unsafeCoerce toListRingUnrestricted
{-# INLINE toListRing #-}

toListRingUnrestricted :: RingBuffer cap a -> Ur [a]
toListRingUnrestricted (UnsafeMkRingBuffer cap# head# len# marr#) =
    runRW# $ \s ->
        case toListRingLoop# marr# cap# head# (len# -# 1#) [] s of
            (# _, xs #) -> Ur xs
{-# INLINE toListRingUnrestricted #-}

-- | Consume and discard a linear ring buffer handle.
consumeRing :: RingBuffer cap a %1 -> Ur ()
consumeRing = unsafeCoerce consumeRingUnrestricted
{-# INLINE consumeRing #-}

consumeRingUnrestricted :: RingBuffer cap a -> Ur ()
consumeRingUnrestricted _ = Ur ()
{-# INLINE consumeRingUnrestricted #-}
