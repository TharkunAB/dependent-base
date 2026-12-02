{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Capacity-indexed bounded FIFO transactional queue ('DTBQueue') built
directly on @GHC.Conc.Sync@. Construction requires a proof @LTNat Zero cap@
ruling out zero-capacity deadlocking queues, and every internal queue state
carries a verified bound @LE sz cap@ over its exact element count.
-}
module Control.Concurrent.STM.TBQueue.Dependent (
    -- * Capacity-indexed bounded queue
    BoundedQueue (..),
    DTBQueue,
    newDTBQueue,
    newDTBQueueIO,

    -- * Pure verified queue transitions
    emptyBoundedQueue,
    tryEnqueueBounded,
    tryDequeueBounded,
    peekBoundedQueue,
    toListBoundedQueue,

    -- * Transactional queue operations
    writeDTBQueue,
    readDTBQueue,
    tryWriteDTBQueue,
    tryReadDTBQueue,
    peekDTBQueue,
    lengthDTBQueue,
    capacityDTBQueue,
    isEmptyDTBQueue,
    isFullDTBQueue,
    flushDTBQueue,
) where

import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.List.Dependent (append)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusSucc, plusZero)
import Data.Nat.Order.Dependent (decLT, ltToLe)
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), reverseVec, toListVec)
import GHC.Conc.Sync (
    STM,
    TVar,
    newTVar,
    newTVarIO,
    readTVar,
    retry,
    writeTVar,
 )
import Prelude (Bool (..), IO, Maybe (..), pure, (>>=))

{- Note [Capacity-indexed two-list STM bounded queue]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'BoundedQueue cap a' maintains a two-list Okasaki FIFO queue with length-indexed
vectors @front :: Vec a frontLen@ and @back :: Vec a backLen@, a cached element
count @sz :: Nat@, a zero-bit equality coercion @(sz ~ plus backLen frontLen)@,
and a bound proof @LE sz cap@.

Placing @backLen@ on the left of @plus@ eliminates arithmetic equality transport
on enqueue: @plus (Succ backLen) frontLen@ reduces definitionally to @Succ sz@,
so 'tryEnqueueBounded' needs zero equality-proof traversal. At runtime, the
capacity guard @decLT sz cap@ compares the unary Peano naturals @sz@ and @cap@
in @O(min sz cap)@ time to produce the updated bound witness @LE (Succ sz) cap@.
Dequeue from a non-empty @front@ uses 'plusSucc' on @backLen@; dequeue from an
empty @front@ reverses @back@ into @front@ using 'reverseVec' and sets
@back = VNil@, where @plus Zero restLen@ reduces definitionally to @restLen@.
-}

-- | Pure two-list FIFO queue with statically bounded size @0 <= sz <= cap@.
data BoundedQueue (cap :: Nat) (a :: Type) where
    MkBoundedQueue ::
        forall {cap :: Nat} {a :: Type}.
        foreach (frontLen :: Nat) ->
        foreach (backLen :: Nat) ->
        foreach (sz :: Nat) ->
        (sz ~ plus backLen frontLen) =>
        !(LE sz cap) ->
        !(Vec a frontLen) ->
        !(Vec a backLen) ->
        BoundedQueue cap a

-- | Construct an empty 'BoundedQueue' of capacity @cap@.
emptyBoundedQueue :: forall (cap :: Nat) a. BoundedQueue cap a
emptyBoundedQueue = MkBoundedQueue Zero Zero Zero LEZero VNil VNil

-- | Enqueue one element when @sz < cap@, or return 'Nothing' when full.
tryEnqueueBounded ::
    forall a.
    foreach (cap :: Nat) ->
    BoundedQueue cap a ->
    a ->
    Maybe (BoundedQueue cap a)
tryEnqueueBounded cap (MkBoundedQueue frontLen backLen sz _ front back) x =
    case decLT sz cap of
        No _ -> Nothing
        Yes lt ->
            Just (MkBoundedQueue frontLen (Succ backLen) (Succ sz) lt front (VCons x back))

-- | Dequeue the oldest element in FIFO order, or return 'Nothing' when empty.
tryDequeueBounded ::
    forall {cap :: Nat} a.
    BoundedQueue cap a ->
    Maybe (a, BoundedQueue cap a)
tryDequeueBounded (MkBoundedQueue frontLen backLen sz leSzCap front back) =
    case front of
        VCons x rest ->
            case frontLen of
                Succ restLen ->
                    case plusSucc backLen restLen of
                        Refl ->
                            case sz of
                                Succ sz' ->
                                    Just (x, MkBoundedQueue restLen backLen sz' (ltToLe leSzCap) rest back)
        VNil ->
            case plusZero backLen of
                Refl ->
                    case reverseVec back of
                        VNil -> Nothing
                        VCons x rest ->
                            case backLen of
                                Succ restLen ->
                                    Just (x, MkBoundedQueue restLen Zero restLen (ltToLe leSzCap) rest VNil)

-- | Inspect the oldest element without removing it.
peekBoundedQueue :: forall {cap :: Nat} a. BoundedQueue cap a -> Maybe a
peekBoundedQueue q =
    case tryDequeueBounded q of
        Nothing -> Nothing
        Just (x, _) -> Just x

-- | Export all queued elements in FIFO order from oldest to newest.
toListBoundedQueue :: forall {cap :: Nat} a. BoundedQueue cap a -> [a]
toListBoundedQueue (MkBoundedQueue _ _ _ _ front back) =
    append (toListVec front) (toListVec (reverseVec back))

-- | Capacity-indexed bounded FIFO transactional queue.
data DTBQueue (cap :: Nat) (a :: Type) where
    MkDTBQueue ::
        forall {cap :: Nat} {a :: Type}.
        foreach (cap0 :: Nat) ->
        (cap ~ cap0) =>
        !(LTNat Zero cap0) ->
        !(TVar (BoundedQueue cap0 a)) ->
        DTBQueue cap a

-- | Allocate a bounded STM queue with statically verified positive capacity @0 < cap@.
newDTBQueue ::
    forall a.
    foreach (cap :: Nat) ->
    LTNat Zero cap ->
    STM (DTBQueue cap a)
newDTBQueue cap posCap =
    newTVar (emptyBoundedQueue @cap @a) >>= (\tv -> pure (MkDTBQueue cap posCap tv))

-- | Allocate a bounded STM queue in 'IO' with statically verified positive capacity @0 < cap@.
newDTBQueueIO ::
    forall a.
    foreach (cap :: Nat) ->
    LTNat Zero cap ->
    IO (DTBQueue cap a)
newDTBQueueIO cap posCap =
    newTVarIO (emptyBoundedQueue @cap @a) >>= (\tv -> pure (MkDTBQueue cap posCap tv))

-- | Write an element to the back of the queue, blocking via 'retry' while full.
writeDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> a -> STM ()
writeDTBQueue (MkDTBQueue cap _ tv) x =
    readTVar tv >>= \q ->
        case tryEnqueueBounded cap q x of
            Nothing -> retry
            Just q' -> writeTVar tv q'

-- | Non-blocking write returning 'False' when the queue is full.
tryWriteDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> a -> STM Bool
tryWriteDTBQueue (MkDTBQueue cap _ tv) x =
    readTVar tv >>= \q ->
        case tryEnqueueBounded cap q x of
            Nothing -> pure False
            Just q' -> writeTVar tv q' >>= (\_ -> pure True)

-- | Read and remove the oldest element, blocking via 'retry' while empty.
readDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> STM a
readDTBQueue (MkDTBQueue _ _ tv) =
    readTVar tv >>= \q ->
        case tryDequeueBounded q of
            Nothing -> retry
            Just (x, q') -> writeTVar tv q' >>= (\_ -> pure x)

-- | Non-blocking read returning 'Nothing' when the queue is empty.
tryReadDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> STM (Maybe a)
tryReadDTBQueue (MkDTBQueue _ _ tv) =
    readTVar tv >>= \q ->
        case tryDequeueBounded q of
            Nothing -> pure Nothing
            Just (x, q') -> writeTVar tv q' >>= (\_ -> pure (Just x))

-- | Read the oldest element without removing it, blocking via 'retry' while empty.
peekDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> STM a
peekDTBQueue (MkDTBQueue _ _ tv) =
    readTVar tv >>= \q ->
        case peekBoundedQueue q of
            Nothing -> retry
            Just x -> pure x

-- | Return the current number of queued elements in O(1).
lengthDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> STM Nat
lengthDTBQueue (MkDTBQueue _ _ tv) =
    readTVar tv >>= \(MkBoundedQueue _ _ sz _ _ _) -> pure sz

-- | Return the statically enforced queue capacity.
capacityDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> Nat
capacityDTBQueue (MkDTBQueue cap _ _) = cap

-- | Return 'True' when the queue currently holds zero elements.
isEmptyDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> STM Bool
isEmptyDTBQueue (MkDTBQueue _ _ tv) =
    readTVar tv >>= \(MkBoundedQueue _ _ sz _ _ _) ->
        case sz of
            Zero -> pure True
            Succ _ -> pure False

-- | Return 'True' when the queue currently holds @cap@ elements.
isFullDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> STM Bool
isFullDTBQueue (MkDTBQueue cap _ tv) =
    readTVar tv >>= \(MkBoundedQueue _ _ sz _ _ _) ->
        case decLT sz cap of
            No _ -> pure True
            Yes _ -> pure False

-- | Drain all currently queued elements in FIFO order without blocking.
flushDTBQueue :: forall {cap :: Nat} a. DTBQueue cap a -> STM [a]
flushDTBQueue (MkDTBQueue _ _ tv) =
    readTVar tv >>= \q ->
        writeTVar tv (emptyBoundedQueue @cap @a) >>= (\_ -> pure (toListBoundedQueue q))
