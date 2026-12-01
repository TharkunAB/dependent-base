{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Lawful mtl-style error capability class ('LawfulMonadError') with
verified algebraic laws ('meThrowBind', 'meCatchPure', 'meCatchThrow',
'meCatchAssoc') and lawful lifting instances across 'Either', 'ExceptT',
'IdentityT', 'ReaderT', 'StateT', and 'WriterT'.
-}
module Control.Monad.Error.Class.Dependent (
    -- * Type-level bridges
    ErrorThrowOp,
    ErrorCatchOp,
    ErrorCatchComp,
    CatchEither,

    -- * Lawful MonadError capability class
    LawfulMonadError (..),
) where

import Control.Monad.Lawful.Dependent (
    BindComp,
    BindOp,
    LawfulMonad (..),
    MonadEq,
    PureOp,
 )
import Control.Monad.Trans.Except.Dependent (
    CatchOp,
    CatchStep,
    ExceptT (..),
    ExceptTEq (..),
    ThrowOp,
    UnExceptT,
    catchE,
    catchPure,
    catchThrow,
    throwBind,
    throwE,
 )
import Control.Monad.Trans.Identity.Dependent (
    IdentityStep,
    IdentityT (..),
    IdentityTEq (..),
    UnIdentityT,
    runIdentityT,
 )
import Control.Monad.Trans.Reader.Dependent (
    ReaderStep,
    ReaderT (..),
    ReaderTEq (..),
    UnReaderT,
    runReaderT,
 )
import Control.Monad.Trans.State.Dependent (
    StateStep,
    StateT (..),
    StateTEq (..),
    UnStateT,
    runStateT,
 )
import Control.Monad.Trans.Writer.Dependent (
    UnWriterT,
    WriterStep,
    WriterT (..),
    WriterTEq (..),
 )
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Either (..))

-- | Type-level bridge for 'mThrowError' in error-capable monad @m@.
type family ErrorThrowOp (e :: Type) (m :: Type -> Type) (a :: Type) (err :: e) :: m a

-- | Type-level bridge for 'mCatchError' in error-capable monad @m@.
type family
    ErrorCatchOp (e :: Type) (m :: Type -> Type) (a :: Type) (mx :: m a) (h :: e %U -> m a) ::
        m a

-- | Nested error handler composition @\err -> catchError (h1 err) h2@.
type ErrorCatchComp ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type).
    (e %U -> m a) -> (e %U -> m a) -> e %U -> m a
type ErrorCatchComp @e @m @a h1 h2 = \err -> ErrorCatchOp e m a (h1 err) h2

-- | Lawful mtl-style error capability class with verified algebraic laws.
class (LawfulMonad m) => LawfulMonadError (e :: Type) (m :: Type -> Type) | m -> e where
    -- | Abort the computation with error @err@.
    mThrowError :: forall a. e -> m a

    -- | Handle an error raised by a computation.
    mCatchError :: forall a. m a -> (e -> m a) -> m a

    -- | Exception law: @throwError err >>= k == throwError err@.
    meThrowBind ::
        forall a b (k :: a %U -> m b).
        foreach (err :: e) ->
        MonadEq m b (BindOp m a b (ErrorThrowOp e m a err) k) (ErrorThrowOp e m b err)

    -- | Exception law: @catchError (pure x) h == pure x@.
    meCatchPure ::
        forall a (h :: e %U -> m a).
        foreach (x :: a) ->
        MonadEq m a (ErrorCatchOp e m a (PureOp m a x) h) (PureOp m a x)

    -- | Exception law: @catchError (throwError err) h == h err@.
    meCatchThrow ::
        forall a (h :: e %U -> m a).
        foreach (err :: e) ->
        MonadEq m a (ErrorCatchOp e m a (ErrorThrowOp e m a err) h) (h err)

    -- | Pointwise congruence of 'mCatchError' in the error handler.
    meCatchCongR ::
        forall a (h1 :: e %U -> m a) (h2 :: e %U -> m a).
        foreach (mx :: m a) ->
        (foreach (err :: e) -> MonadEq m a (h1 err) (h2 err)) ->
        MonadEq m a (ErrorCatchOp e m a mx h1) (ErrorCatchOp e m a mx h2)

    -- | Exception law: @catchError (catchError mx h1) h2 == catchError mx (\err -> catchError (h1 err) h2)@.
    meCatchAssoc ::
        forall a (h1 :: e %U -> m a) (h2 :: e %U -> m a).
        foreach (mx :: m a) ->
        MonadEq
            m
            a
            (ErrorCatchOp e m a (ErrorCatchOp e m a mx h1) h2)
            (ErrorCatchOp e m a mx (ErrorCatchComp @e @m @a h1 h2))

-- Base instance: Either e

-- | Type-level catch on @Either e a@.
type family
    CatchEither (e :: Type) (a :: Type) (mx :: Either e a) (h :: e %U -> Either e a) ::
        Either e a
    where
    CatchEither _ _ (Left err) h = h err
    CatchEither _ _ (Right x) _ = Right x

type instance ErrorThrowOp e (Either e) a err = Left err
type instance ErrorCatchOp e (Either e) a mx h = CatchEither e a mx h

instance LawfulMonadError e (Either e) where
    mThrowError = Left
    mCatchError (Left err) h = h err
    mCatchError (Right x) _ = Right x
    meThrowBind _ = Refl
    meCatchPure _ = Refl
    meCatchThrow _ = Refl
    meCatchCongR mx eq = case mx of
        Left err -> eq err
        Right _ -> Refl
    meCatchAssoc mx = case mx of
        Left _ -> Refl
        Right _ -> Refl

-- Base transformer instance: ExceptT e m

type instance ErrorThrowOp e (ExceptT e m) a err = ThrowOp @e @m @a err
type instance ErrorCatchOp e (ExceptT e m) a mx h = CatchOp @e @m @a mx h

instance (LawfulMonad m) => LawfulMonadError e (ExceptT e m) where
    mThrowError = throwE
    mCatchError = catchE
    meThrowBind @a @b @k = throwBind @e @m @a @b @k
    meCatchPure @a @h = catchPure @e @m @a @h
    meCatchThrow @a @h = catchThrow @e @m @a @h
    meCatchCongR @a @h1 @h2 mx = case mx of
        MkExceptT inner -> \eq ->
            MkExceptTEq
                ( mBindCong
                    @m
                    @(Either e a)
                    @(Either e a)
                    @inner
                    @(CatchStep @e @m @a h1)
                    @(CatchStep @e @m @a h2)
                    inner
                    (mRefl @m @(Either e a) @inner)
                    ( \res -> case res of
                        Left err -> case eq err of MkExceptTEq eqE -> eqE
                        Right val -> mRefl @m @(Either e a) @(PureOp m (Either e a) (Right val))
                    )
                )
    meCatchAssoc @a @h1 @h2 mx = case mx of
        MkExceptT inner ->
            MkExceptTEq
                ( mTrans
                    @m
                    @(Either e a)
                    @(BindOp m (Either e a) (Either e a) (BindOp m (Either e a) (Either e a) inner (CatchStep @e @m @a h1)) (CatchStep @e @m @a h2))
                    @(BindOp m (Either e a) (Either e a) inner (BindComp @m @(Either e a) @(Either e a) @(Either e a) (CatchStep @e @m @a h1) (CatchStep @e @m @a h2)))
                    @(BindOp m (Either e a) (Either e a) inner (CatchStep @e @m @a (ErrorCatchComp @e @(ExceptT e m) @a h1 h2)))
                    ( mAssoc
                        @m
                        @(Either e a)
                        @(Either e a)
                        @(Either e a)
                        @(CatchStep @e @m @a h1)
                        @(CatchStep @e @m @a h2)
                        inner
                    )
                    ( mBindCong
                        @m
                        @(Either e a)
                        @(Either e a)
                        @inner
                        @(BindComp @m @(Either e a) @(Either e a) @(Either e a) (CatchStep @e @m @a h1) (CatchStep @e @m @a h2))
                        @(CatchStep @e @m @a (ErrorCatchComp @e @(ExceptT e m) @a h1 h2))
                        inner
                        (mRefl @m @(Either e a) @inner)
                        ( \res -> case res of
                            Left err ->
                                mRefl
                                    @m
                                    @(Either e a)
                                    @(BindOp m (Either e a) (Either e a) (UnExceptT (h1 err)) (CatchStep @e @m @a h2))
                            Right val ->
                                mLeftId @m @(Either e a) @(Either e a) @(Right val) @(CatchStep @e @m @a h2)
                        )
                    )
                )

-- Lifting instance: IdentityT m

type instance ErrorThrowOp e (IdentityT m) a err = MkIdentityT (ErrorThrowOp e m a err)
type instance
    ErrorCatchOp e (IdentityT m) a mx h =
        MkIdentityT (ErrorCatchOp e m a (UnIdentityT mx) (IdentityStep @m @e @a h))

instance (LawfulMonadError e m) => LawfulMonadError e (IdentityT m) where
    mThrowError err = MkIdentityT (mThrowError err)
    mCatchError (MkIdentityT mx) h = MkIdentityT (mCatchError mx (\err -> runIdentityT (h err)))
    meThrowBind @a @b @k err =
        MkIdentityTEq (meThrowBind @e @m @a @b @(IdentityStep @m @a @b k) err)
    meCatchPure @a @h x =
        MkIdentityTEq (meCatchPure @e @m @a @(IdentityStep @m @e @a h) x)
    meCatchThrow @a @h err =
        MkIdentityTEq (meCatchThrow @e @m @a @(IdentityStep @m @e @a h) err)
    meCatchCongR @a @h1 @h2 mx = case mx of
        MkIdentityT inner -> \eq ->
            MkIdentityTEq
                ( meCatchCongR
                    @e
                    @m
                    @a
                    @(IdentityStep @m @e @a h1)
                    @(IdentityStep @m @e @a h2)
                    inner
                    (\err -> case eq err of MkIdentityTEq eqE -> eqE)
                )
    meCatchAssoc @a @h1 @h2 mx = case mx of
        MkIdentityT inner ->
            MkIdentityTEq
                ( mTrans
                    @m
                    @a
                    @(ErrorCatchOp e m a (ErrorCatchOp e m a inner (IdentityStep @m @e @a h1)) (IdentityStep @m @e @a h2))
                    @(ErrorCatchOp e m a inner (ErrorCatchComp @e @m @a (IdentityStep @m @e @a h1) (IdentityStep @m @e @a h2)))
                    @(ErrorCatchOp e m a inner (IdentityStep @m @e @a (ErrorCatchComp @e @(IdentityT m) @a h1 h2)))
                    (meCatchAssoc @e @m @a @(IdentityStep @m @e @a h1) @(IdentityStep @m @e @a h2) inner)
                    ( meCatchCongR
                        @e
                        @m
                        @a
                        @(ErrorCatchComp @e @m @a (IdentityStep @m @e @a h1) (IdentityStep @m @e @a h2))
                        @(IdentityStep @m @e @a (ErrorCatchComp @e @(IdentityT m) @a h1 h2))
                        inner
                        (\err -> mRefl @m @a @(ErrorCatchOp e m a (UnIdentityT (h1 err)) (IdentityStep @m @e @a h2)))
                    )
                )

-- Lifting instance: ReaderT r m

type instance ErrorThrowOp e (ReaderT r m) a err = MkReaderT (\_ -> ErrorThrowOp e m a err)
type instance
    ErrorCatchOp e (ReaderT r m) a mx h =
        MkReaderT (\env -> ErrorCatchOp e m a (UnReaderT mx env) (ReaderStep @r @m @e @a h env))

instance (LawfulMonadError e m) => LawfulMonadError e (ReaderT r m) where
    mThrowError err = MkReaderT (\_ -> mThrowError err)
    mCatchError (MkReaderT f) h = MkReaderT (\env -> mCatchError (f env) (\err -> runReaderT (h err) env))
    meThrowBind @a @b @k err =
        MkReaderTEq (\env -> meThrowBind @e @m @a @b @(ReaderStep @r @m @a @b k env) err)
    meCatchPure @a @h x =
        MkReaderTEq (\env -> meCatchPure @e @m @a @(ReaderStep @r @m @e @a h env) x)
    meCatchThrow @a @h err =
        MkReaderTEq (\env -> meCatchThrow @e @m @a @(ReaderStep @r @m @e @a h env) err)
    meCatchCongR @a @h1 @h2 mx = case mx of
        MkReaderT f -> \eq ->
            MkReaderTEq
                ( \env ->
                    meCatchCongR
                        @e
                        @m
                        @a
                        @(ReaderStep @r @m @e @a h1 env)
                        @(ReaderStep @r @m @e @a h2 env)
                        (f env)
                        (\err -> case eq err of MkReaderTEq eqE -> eqE env)
                )
    meCatchAssoc @a @h1 @h2 mx = case mx of
        MkReaderT f ->
            MkReaderTEq
                ( \env ->
                    mTrans
                        @m
                        @a
                        @(ErrorCatchOp e m a (ErrorCatchOp e m a (f env) (ReaderStep @r @m @e @a h1 env)) (ReaderStep @r @m @e @a h2 env))
                        @(ErrorCatchOp e m a (f env) (ErrorCatchComp @e @m @a (ReaderStep @r @m @e @a h1 env) (ReaderStep @r @m @e @a h2 env)))
                        @(ErrorCatchOp e m a (f env) (ReaderStep @r @m @e @a (ErrorCatchComp @e @(ReaderT r m) @a h1 h2) env))
                        ( meCatchAssoc
                            @e
                            @m
                            @a
                            @(ReaderStep @r @m @e @a h1 env)
                            @(ReaderStep @r @m @e @a h2 env)
                            (f env)
                        )
                        ( meCatchCongR
                            @e
                            @m
                            @a
                            @(ErrorCatchComp @e @m @a (ReaderStep @r @m @e @a h1 env) (ReaderStep @r @m @e @a h2 env))
                            @(ReaderStep @r @m @e @a (ErrorCatchComp @e @(ReaderT r m) @a h1 h2) env)
                            (f env)
                            (\err -> mRefl @m @a @(ErrorCatchOp e m a (UnReaderT (h1 err) env) (ReaderStep @r @m @e @a h2 env)))
                        )
                )

-- Lifting instance: StateT s m

-- | Type-level handler unwrapping 'StateT' at state @st@.
type StateCatchStep ::
    forall (s :: Type) (m :: Type -> Type) (e :: Type) (a :: Type).
    (e %U -> StateT s m a) -> s -> e %U -> m (a, s)
type StateCatchStep @s @m @e @a h st = \err -> UnStateT (h err) st

type instance ErrorThrowOp e (StateT s m) a err = MkStateT (\_ -> ErrorThrowOp e m (a, s) err)
type instance
    ErrorCatchOp e (StateT s m) a mx h =
        MkStateT (\st -> ErrorCatchOp e m (a, s) (UnStateT mx st) (StateCatchStep @s @m @e @a h st))

instance (LawfulMonadError e m) => LawfulMonadError e (StateT s m) where
    mThrowError err = MkStateT (\_ -> mThrowError err)
    mCatchError (MkStateT f) h = MkStateT (\st -> mCatchError (f st) (\err -> runStateT (h err) st))
    meThrowBind @a @b @k err =
        MkStateTEq (\_ -> meThrowBind @e @m @(a, s) @(b, s) @(StateStep @s @m @a @b k) err)
    meCatchPure @a @h x =
        MkStateTEq (\st -> meCatchPure @e @m @(a, s) @(StateCatchStep @s @m @e @a h st) (x, st))
    meCatchThrow @a @h err =
        MkStateTEq (\st -> meCatchThrow @e @m @(a, s) @(StateCatchStep @s @m @e @a h st) err)
    meCatchCongR @a @h1 @h2 mx = case mx of
        MkStateT f -> \eq ->
            MkStateTEq
                ( \st ->
                    meCatchCongR
                        @e
                        @m
                        @(a, s)
                        @(StateCatchStep @s @m @e @a h1 st)
                        @(StateCatchStep @s @m @e @a h2 st)
                        (f st)
                        (\err -> case eq err of MkStateTEq eqE -> eqE st)
                )
    meCatchAssoc @a @h1 @h2 mx = case mx of
        MkStateT f ->
            MkStateTEq
                ( \st ->
                    mTrans
                        @m
                        @(a, s)
                        @(ErrorCatchOp e m (a, s) (ErrorCatchOp e m (a, s) (f st) (StateCatchStep @s @m @e @a h1 st)) (StateCatchStep @s @m @e @a h2 st))
                        @(ErrorCatchOp e m (a, s) (f st) (ErrorCatchComp @e @m @(a, s) (StateCatchStep @s @m @e @a h1 st) (StateCatchStep @s @m @e @a h2 st)))
                        @(ErrorCatchOp e m (a, s) (f st) (StateCatchStep @s @m @e @a (ErrorCatchComp @e @(StateT s m) @a h1 h2) st))
                        ( meCatchAssoc
                            @e
                            @m
                            @(a, s)
                            @(StateCatchStep @s @m @e @a h1 st)
                            @(StateCatchStep @s @m @e @a h2 st)
                            (f st)
                        )
                        ( meCatchCongR
                            @e
                            @m
                            @(a, s)
                            @(ErrorCatchComp @e @m @(a, s) (StateCatchStep @s @m @e @a h1 st) (StateCatchStep @s @m @e @a h2 st))
                            @(StateCatchStep @s @m @e @a (ErrorCatchComp @e @(StateT s m) @a h1 h2) st)
                            (f st)
                            (\err -> mRefl @m @(a, s) @(ErrorCatchOp e m (a, s) (UnStateT (h1 err) st) (StateCatchStep @s @m @e @a h2 st)))
                        )
                )

-- Lifting instance: WriterT w m

-- | Type-level handler unwrapping 'WriterT' at accumulator @acc@.
type WriterCatchStep ::
    forall (w :: Type) (m :: Type -> Type) (e :: Type) (a :: Type).
    (e %U -> WriterT w m a) -> w -> e %U -> m (a, w)
type WriterCatchStep @w @m @e @a h acc = \err -> UnWriterT (h err) acc

type instance ErrorThrowOp e (WriterT w m) a err = MkWriterT (\_ -> ErrorThrowOp e m (a, w) err)
type instance
    ErrorCatchOp e (WriterT w m) a mx h =
        MkWriterT (\acc -> ErrorCatchOp e m (a, w) (UnWriterT mx acc) (WriterCatchStep @w @m @e @a h acc))

instance (LawfulMonadError e m) => LawfulMonadError e (WriterT w m) where
    mThrowError err = MkWriterT (\_ -> mThrowError err)
    mCatchError (MkWriterT f) h =
        MkWriterT (\acc -> mCatchError (f acc) (\err -> case h err of MkWriterT g -> g acc))
    meThrowBind @a @b @k err =
        MkWriterTEq (\_ -> meThrowBind @e @m @(a, w) @(b, w) @(WriterStep @w @m @a @b k) err)
    meCatchPure @a @h x =
        MkWriterTEq (\acc -> meCatchPure @e @m @(a, w) @(WriterCatchStep @w @m @e @a h acc) (x, acc))
    meCatchThrow @a @h err =
        MkWriterTEq (\acc -> meCatchThrow @e @m @(a, w) @(WriterCatchStep @w @m @e @a h acc) err)
    meCatchCongR @a @h1 @h2 mx = case mx of
        MkWriterT f -> \eq ->
            MkWriterTEq
                ( \acc ->
                    meCatchCongR
                        @e
                        @m
                        @(a, w)
                        @(WriterCatchStep @w @m @e @a h1 acc)
                        @(WriterCatchStep @w @m @e @a h2 acc)
                        (f acc)
                        (\err -> case eq err of MkWriterTEq eqE -> eqE acc)
                )
    meCatchAssoc @a @h1 @h2 mx = case mx of
        MkWriterT f ->
            MkWriterTEq
                ( \acc ->
                    mTrans
                        @m
                        @(a, w)
                        @(ErrorCatchOp e m (a, w) (ErrorCatchOp e m (a, w) (f acc) (WriterCatchStep @w @m @e @a h1 acc)) (WriterCatchStep @w @m @e @a h2 acc))
                        @(ErrorCatchOp e m (a, w) (f acc) (ErrorCatchComp @e @m @(a, w) (WriterCatchStep @w @m @e @a h1 acc) (WriterCatchStep @w @m @e @a h2 acc)))
                        @(ErrorCatchOp e m (a, w) (f acc) (WriterCatchStep @w @m @e @a (ErrorCatchComp @e @(WriterT w m) @a h1 h2) acc))
                        ( meCatchAssoc
                            @e
                            @m
                            @(a, w)
                            @(WriterCatchStep @w @m @e @a h1 acc)
                            @(WriterCatchStep @w @m @e @a h2 acc)
                            (f acc)
                        )
                        ( meCatchCongR
                            @e
                            @m
                            @(a, w)
                            @(ErrorCatchComp @e @m @(a, w) (WriterCatchStep @w @m @e @a h1 acc) (WriterCatchStep @w @m @e @a h2 acc))
                            @(WriterCatchStep @w @m @e @a (ErrorCatchComp @e @(WriterT w m) @a h1 h2) acc)
                            (f acc)
                            (\err -> mRefl @m @(a, w) @(ErrorCatchOp e m (a, w) (UnWriterT (h1 err) acc) (WriterCatchStep @w @m @e @a h2 acc)))
                        )
                )
