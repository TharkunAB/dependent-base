{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Retained-argument-friendly chaining combinators for 'Maybe', 'Either',
'Sigma', 'Dec', and 'ExceptT'. These combinators flatten nested @case@ chains
while preserving @foreach@-bound variables for downstream dependent indices
and proof terms, and support attaching structured error values.
-}
module Control.Monad.Chain.Dependent (
    -- * Retained-continuation Maybe chaining
    bindMaybeDep,
    (>>=?),
    bindMaybeDep2,
    withMaybeDep,
    guardMaybe,
    decToMaybe,
    bindDecMaybe,

    -- * Retained-continuation Either chaining with structured errors
    bindEitherDep,
    (>>=!),
    bindEitherDep2,
    withEitherDep,
    noteMaybe,
    mapErrorEither,
    guardEither,
    decToEither,
    bindDecEither,

    -- * Sigma-unpacking retained chains
    withSigmaMaybeDep,
    bindSigmaMaybeDep,
    bindSigmaEitherDep,

    -- * Retained-continuation ExceptT chaining
    bindExceptTDep,
) where

import Control.Monad.Lawful.Dependent (LawfulMonad (..))
import Control.Monad.Trans.Except.Dependent (ExceptT (..), runExceptT)
import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (U)
import Prelude (Bool (..), Either (..), Maybe (..))

infixl 1 >>=?
infixl 1 >>=!

-- | Chain a 'Maybe' computation whose continuation inspects the bound value as a retained @foreach@ variable.
bindMaybeDep :: forall a b. Maybe a -> (foreach (x :: a) -> Maybe b) -> Maybe b
bindMaybeDep Nothing _ = Nothing
bindMaybeDep (Just x) k = k x

-- | Infix operator synonym for 'bindMaybeDep'.
(>>=?) :: forall a b. Maybe a -> (foreach (x :: a) -> Maybe b) -> Maybe b
(>>=?) = bindMaybeDep

-- | Chain two independent 'Maybe' computations into a retained two-argument continuation.
bindMaybeDep2 ::
    forall a b c.
    Maybe a ->
    Maybe b ->
    (foreach (x :: a) -> foreach (y :: b) -> Maybe c) ->
    Maybe c
bindMaybeDep2 Nothing _ _ = Nothing
bindMaybeDep2 (Just _) Nothing _ = Nothing
bindMaybeDep2 (Just x) (Just y) k = k x y

-- | Eliminate a 'Maybe' with a fallback value and a retained-argument continuation.
withMaybeDep :: forall a r. Maybe a -> r -> (foreach (x :: a) -> r) -> r
withMaybeDep Nothing def _ = def
withMaybeDep (Just x) _ k = k x

-- | Succeed with @Just ()@ when the boolean condition holds, or fail with 'Nothing'.
guardMaybe :: Bool -> Maybe ()
guardMaybe False = Nothing
guardMaybe True = Just ()

-- | Convert a decision @Dec p@ into @Maybe p@, discarding the refutation on 'No'.
decToMaybe :: forall p. Dec p -> Maybe p
decToMaybe (No _) = Nothing
decToMaybe (Yes pf) = Just pf

-- | Chain a decision @Dec p@ into a 'Maybe' continuation receiving the witness @p@.
bindDecMaybe :: forall p b. Dec p -> (p -> Maybe b) -> Maybe b
bindDecMaybe (No _) _ = Nothing
bindDecMaybe (Yes pf) k = k pf

-- | Chain an 'Either' computation whose continuation inspects the bound value as a retained @foreach@ variable.
bindEitherDep :: forall e a b. Either e a -> (foreach (x :: a) -> Either e b) -> Either e b
bindEitherDep (Left err) _ = Left err
bindEitherDep (Right x) k = k x

-- | Infix operator synonym for 'bindEitherDep'.
(>>=!) :: forall e a b. Either e a -> (foreach (x :: a) -> Either e b) -> Either e b
(>>=!) = bindEitherDep

-- | Chain two independent 'Either' computations into a retained two-argument continuation.
bindEitherDep2 ::
    forall e a b c.
    Either e a ->
    Either e b ->
    (foreach (x :: a) -> foreach (y :: b) -> Either e c) ->
    Either e c
bindEitherDep2 (Left err) _ _ = Left err
bindEitherDep2 (Right _) (Left err) _ = Left err
bindEitherDep2 (Right x) (Right y) k = k x y

-- | Eliminate an 'Either' with retained-argument handlers for both error and success branches.
withEitherDep ::
    forall e a r.
    Either e a ->
    (foreach (err :: e) -> r) ->
    (foreach (x :: a) -> r) ->
    r
withEitherDep (Left err) onErr _ = onErr err
withEitherDep (Right x) _ onOk = onOk x

-- | Attach a structured error @err@ to a 'Maybe' failure, producing @Either e a@.
noteMaybe :: forall e a. e -> Maybe a -> Either e a
noteMaybe err Nothing = Left err
noteMaybe _ (Just x) = Right x

-- | Map a structured error transformation over the 'Left' branch of an 'Either'.
mapErrorEither :: forall e e' a. (e -> e') -> Either e a -> Either e' a
mapErrorEither f (Left err) = Left (f err)
mapErrorEither _ (Right x) = Right x

-- | Succeed with @Right ()@ when the boolean condition holds, or fail with @Left err@.
guardEither :: forall e. e -> Bool -> Either e ()
guardEither err False = Left err
guardEither _ True = Right ()

-- | Convert a decision @Dec p@ into @Either e p@, attaching structured error @err@ on 'No'.
decToEither :: forall e p. e -> Dec p -> Either e p
decToEither err (No _) = Left err
decToEither _ (Yes pf) = Right pf

-- | Chain a decision @Dec p@ into an 'Either' continuation, failing with @err@ on 'No'.
bindDecEither :: forall e p b. e -> Dec p -> (p -> Either e b) -> Either e b
bindDecEither err (No _) _ = Left err
bindDecEither _ (Yes pf) k = k pf

-- | Eliminate @Maybe (Sigma a p)@, unpacking the retained witness and its dependent payload.
withSigmaMaybeDep ::
    forall a (p :: a %U -> Type) r.
    Maybe (Sigma a p) ->
    r ->
    (foreach (x :: a) -> p x -> r) ->
    r
withSigmaMaybeDep Nothing def _ = def
withSigmaMaybeDep (Just (Pair x px)) _ k = k x px

-- | Chain @Maybe (Sigma a p)@ into a continuation receiving both the retained @x@ and payload @p x@.
bindSigmaMaybeDep ::
    forall a (p :: a %U -> Type) b.
    Maybe (Sigma a p) ->
    (foreach (x :: a) -> p x -> Maybe b) ->
    Maybe b
bindSigmaMaybeDep Nothing _ = Nothing
bindSigmaMaybeDep (Just (Pair x px)) k = k x px

-- | Chain @Either e (Sigma a p)@ into a continuation receiving both the retained @x@ and payload @p x@.
bindSigmaEitherDep ::
    forall e a (p :: a %U -> Type) b.
    Either e (Sigma a p) ->
    (foreach (x :: a) -> p x -> Either e b) ->
    Either e b
bindSigmaEitherDep (Left err) _ = Left err
bindSigmaEitherDep (Right (Pair x px)) k = k x px

-- | Chain an 'ExceptT' computation whose continuation inspects the bound value as a retained @foreach@ variable.
bindExceptTDep ::
    forall e m a b.
    (LawfulMonad m) =>
    ExceptT e m a ->
    (foreach (x :: a) -> ExceptT e m b) ->
    ExceptT e m b
bindExceptTDep (MkExceptT mx) k =
    MkExceptT
        ( mBind
            mx
            ( \res -> case res of
                Left err -> mPure (Left err)
                Right val -> runExceptT (k val)
            )
        )
