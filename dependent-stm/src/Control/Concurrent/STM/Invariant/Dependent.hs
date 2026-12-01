{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Invariant-carrying transactional variables ('InvTVar') and transactional
synchronizing cells ('DTMVar') built directly on @GHC.Conc.Sync@ with zero
external dependencies.
-}
module Control.Concurrent.STM.Invariant.Dependent (
    -- * Core STM helpers
    checkSTM,

    -- * Invariant-carrying TVars
    InvTVar,
    newInvTVar,
    newInvTVarIO,
    readInvTVar,
    readInvTVarIO,
    writeInvTVar,
    modifyInvTVar,
    stateInvTVar,
    waitUntilInvTVar,
    waitUpdateInvTVar,

    -- * Transactional synchronizing cells
    DTMVar,
    newEmptyDTMVar,
    newEmptyDTMVarIO,
    newDTMVar,
    newDTMVarIO,
    takeDTMVar,
    putDTMVar,
    readDTMVar,
    tryTakeDTMVar,
    tryPutDTMVar,
    swapDTMVar,
    isEmptyDTMVar,
) where

import Data.Kind (Type)
import Data.Sigma.Dependent (Sigma (..))
import Data.Type.Equality.Dependent (U)
import GHC.Conc.Sync (
    STM,
    TVar,
    newTVar,
    newTVarIO,
    readTVar,
    readTVarIO,
    retry,
    writeTVar,
 )
import Prelude (Bool (..), IO, Maybe (..), pure, (>>=))

{- Note [Invariant-carrying transactional variables]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'InvTVar p a' wraps an ordinary @TVar (Sigma a p)@. Every constructor and
writer requires a proof @p x@ alongside the stored value @x@. Because
'MkInvTVar' is not exported, every read from an 'InvTVar p a' inside any
concurrent transaction yields a @Sigma a p@ guaranteed to satisfy @p@.
Blocking updates ('waitUntilInvTVar' and 'waitUpdateInvTVar') compose
directly with STM 'retry' and 'orElse'.
-}

-- | Succeed when the guard holds, or abort and block the STM transaction via 'retry'.
checkSTM :: Bool -> STM ()
checkSTM True = pure ()
checkSTM False = retry

-- | Transactional variable whose stored value always satisfies dependent predicate @p@.
newtype InvTVar (a :: Type) (p :: a %U -> Type) = MkInvTVar (TVar (Sigma a p))

-- | Allocate an 'InvTVar' inside STM with an initial value and invariant witness.
newInvTVar ::
    forall {a :: Type} (p :: a %U -> Type).
    foreach (x :: a) ->
    p x ->
    STM (InvTVar a p)
newInvTVar x px = newTVar (Pair x px) >>= (\tv -> pure (MkInvTVar tv))

-- | Allocate an 'InvTVar' in 'IO' with an initial value and invariant witness.
newInvTVarIO ::
    forall {a :: Type} (p :: a %U -> Type).
    foreach (x :: a) ->
    p x ->
    IO (InvTVar a p)
newInvTVarIO x px = newTVarIO (Pair x px) >>= (\tv -> pure (MkInvTVar tv))

-- | Read the stored value together with its invariant proof inside STM.
readInvTVar :: forall {a :: Type} (p :: a %U -> Type). InvTVar a p -> STM (Sigma a p)
readInvTVar (MkInvTVar tv) = readTVar tv

-- | Read the stored value together with its invariant proof in 'IO' without a transaction.
readInvTVarIO :: forall {a :: Type} (p :: a %U -> Type). InvTVar a p -> IO (Sigma a p)
readInvTVarIO (MkInvTVar tv) = readTVarIO tv

-- | Overwrite an 'InvTVar' with a new value accompanied by a fresh proof of @p@.
writeInvTVar ::
    forall {a :: Type} (p :: a %U -> Type).
    InvTVar a p ->
    foreach (x :: a) ->
    p x ->
    STM ()
writeInvTVar (MkInvTVar tv) x px = writeTVar tv (Pair x px)

-- | Atomically transform the stored value while preserving invariant @p@.
modifyInvTVar ::
    forall {a :: Type} (p :: a %U -> Type).
    InvTVar a p ->
    (foreach (x :: a) -> p x -> Sigma a p) ->
    STM ()
modifyInvTVar (MkInvTVar tv) f =
    readTVar tv >>= (\(Pair x px) -> writeTVar tv (f x px))

-- | Atomically update an 'InvTVar' while returning a result @r@.
stateInvTVar ::
    forall {a :: Type} (p :: a %U -> Type) r.
    InvTVar a p ->
    (foreach (x :: a) -> p x -> (r, Sigma a p)) ->
    STM r
stateInvTVar (MkInvTVar tv) f =
    readTVar tv >>= \(Pair x px) ->
        case f x px of
            (res, nextPair) -> writeTVar tv nextPair >>= (\_ -> pure res)

-- | Block via 'retry' until the stored value and its proof satisfy a projection returning 'Just'.
waitUntilInvTVar ::
    forall {a :: Type} (p :: a %U -> Type) r.
    InvTVar a p ->
    (foreach (x :: a) -> p x -> Maybe r) ->
    STM r
waitUntilInvTVar (MkInvTVar tv) checkPred =
    readTVar tv >>= \(Pair x px) ->
        case checkPred x px of
            Nothing -> retry
            Just res -> pure res

-- | Block via 'retry' until an invariant-preserving transition is enabled, then commit it.
waitUpdateInvTVar ::
    forall {a :: Type} (p :: a %U -> Type) r.
    InvTVar a p ->
    (foreach (x :: a) -> p x -> Maybe (r, Sigma a p)) ->
    STM r
waitUpdateInvTVar (MkInvTVar tv) step =
    readTVar tv >>= \(Pair x px) ->
        case step x px of
            Nothing -> retry
            Just (res, nextPair) -> writeTVar tv nextPair >>= (\_ -> pure res)

-- | Transactional synchronizing cell holding zero or one value.
newtype DTMVar (a :: Type) = MkDTMVar (TVar (Maybe a))

-- | Create an empty 'DTMVar' inside STM.
newEmptyDTMVar :: forall a. STM (DTMVar a)
newEmptyDTMVar = newTVar Nothing >>= (\tv -> pure (MkDTMVar tv))

-- | Create an empty 'DTMVar' in 'IO'.
newEmptyDTMVarIO :: forall a. IO (DTMVar a)
newEmptyDTMVarIO = newTVarIO Nothing >>= (\tv -> pure (MkDTMVar tv))

-- | Create a full 'DTMVar' inside STM.
newDTMVar :: forall a. a -> STM (DTMVar a)
newDTMVar x = newTVar (Just x) >>= (\tv -> pure (MkDTMVar tv))

-- | Create a full 'DTMVar' in 'IO'.
newDTMVarIO :: forall a. a -> IO (DTMVar a)
newDTMVarIO x = newTVarIO (Just x) >>= (\tv -> pure (MkDTMVar tv))

-- | Take the value from a 'DTMVar', blocking via 'retry' while empty.
takeDTMVar :: forall a. DTMVar a -> STM a
takeDTMVar (MkDTMVar tv) =
    readTVar tv >>= \m -> case m of
        Nothing -> retry
        Just x -> writeTVar tv Nothing >>= (\_ -> pure x)

-- | Put a value into an empty 'DTMVar', blocking via 'retry' while full.
putDTMVar :: forall a. DTMVar a -> a -> STM ()
putDTMVar (MkDTMVar tv) x =
    readTVar tv >>= \m -> case m of
        Just _ -> retry
        Nothing -> writeTVar tv (Just x)

-- | Read the value from a 'DTMVar' without emptying it, blocking while empty.
readDTMVar :: forall a. DTMVar a -> STM a
readDTMVar (MkDTMVar tv) =
    readTVar tv >>= \m -> case m of
        Nothing -> retry
        Just x -> pure x

-- | Non-blocking take returning 'Nothing' when the 'DTMVar' is empty.
tryTakeDTMVar :: forall a. DTMVar a -> STM (Maybe a)
tryTakeDTMVar (MkDTMVar tv) =
    readTVar tv >>= \m -> case m of
        Nothing -> pure Nothing
        Just x -> writeTVar tv Nothing >>= (\_ -> pure (Just x))

-- | Non-blocking put returning 'False' when the 'DTMVar' is already full.
tryPutDTMVar :: forall a. DTMVar a -> a -> STM Bool
tryPutDTMVar (MkDTMVar tv) x =
    readTVar tv >>= \m -> case m of
        Just _ -> pure False
        Nothing -> writeTVar tv (Just x) >>= (\_ -> pure True)

-- | Replace the contents of a full 'DTMVar' and return the previous value, blocking while empty.
swapDTMVar :: forall a. DTMVar a -> a -> STM a
swapDTMVar (MkDTMVar tv) newVal =
    readTVar tv >>= \m -> case m of
        Nothing -> retry
        Just oldVal -> writeTVar tv (Just newVal) >>= (\_ -> pure oldVal)

-- | Return 'True' when the 'DTMVar' currently holds no value.
isEmptyDTMVar :: forall a. DTMVar a -> STM Bool
isEmptyDTMVar (MkDTMVar tv) =
    readTVar tv >>= \m -> case m of
        Nothing -> pure True
        Just _ -> pure False
