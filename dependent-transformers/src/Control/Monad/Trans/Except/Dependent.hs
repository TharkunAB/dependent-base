{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Verified exception monad transformer ('ExceptT') with FunExt-free setoid
monad laws, transformer lifting laws, and exception algebraic laws
('throwBind', 'catchPure', 'catchThrow', 'catchAssoc').
-}
module Control.Monad.Trans.Except.Dependent (
    -- * ExceptT type and equivalence
    ExceptT (..),
    runExceptT,
    UnExceptT,
    ExceptTEq (..),
    RunExceptStep,
    ExceptStep,
    ExceptLiftCont,

    -- * Exception operations and type-level bridges
    throwE,
    catchE,
    withExceptT,
    noteExceptT,
    hoistEither,
    decExceptT,
    guardExceptT,
    exceptT,
    ThrowOp,
    RunCatchStep,
    CatchStep,
    CatchOp,
    RunWithExceptStep,
    WithExceptStep,
    WithExceptOp,
    ErrorId,
    ErrorComp,
    NoteEither,
    NoteExceptOp,
    HoistEitherOp,

    -- * Verified exception algebraic laws
    throwBind,
    catchPure,
    catchThrow,
    catchAssoc,
    withExceptPure,
    withExceptThrow,
    withExceptId,
    withExceptComp,
    noteExceptNothing,
    noteExceptJust,
    hoistEitherLeft,
    hoistEitherRight,
) where

import Control.Monad.Lawful.Dependent (
    BindComp,
    BindOp,
    LawfulMonad (..),
    LawfulMonadTrans (..),
    LiftComp,
    LiftOp,
    MonadEq,
    PureFun,
    PureOp,
 )
import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (Matchability, U)
import Prelude (Bool (..), Either (..), Maybe (..))

-- | Exception monad transformer layering error @e@ over monad @m@.
data ExceptT (e :: Type) (m :: Type -> Type) (a :: Type) = MkExceptT (m (Either e a))

-- | Run an 'ExceptT' computation, exposing @Either e a@ inside monad @m@.
runExceptT :: forall e m a. ExceptT e m a -> m (Either e a)
runExceptT (MkExceptT mx) = mx

-- | Type-level projection of the inner computation inside 'ExceptT'.
type family UnExceptT (x :: ExceptT e m a) :: m (Either e a) where
    UnExceptT (MkExceptT mx) = mx

-- | Type-level 'Either' case split for 'ExceptT' bind.
type family
    RunExceptStep
        (m :: Type -> Type)
        (e :: Type)
        (a :: Type)
        (b :: Type)
        (k :: a %U -> ExceptT e m b)
        (res :: Either e a) ::
        m (Either e b)
    where
    RunExceptStep m e a b _ (Left err) = PureOp m (Either e b) (Left err)
    RunExceptStep m e a b k (Right val) = UnExceptT (k val)

-- | Type-level lambda wrapping 'RunExceptStep' for 'BindOp'.
type ExceptStep ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> ExceptT e m b) -> Either e a %U -> m (Either e b)
type ExceptStep @e @m @a @b k = \res -> RunExceptStep m e a b k res

-- | Type-level lift continuation wrapping each value in 'Right'.
type ExceptLiftCont :: forall (e :: Type) (m :: Type -> Type) (a :: Type). a %U -> m (Either e a)
type ExceptLiftCont @e @m @a = \x -> PureOp m (Either e a) (Right x)

-- | Setoid equivalence lifted through 'ExceptT'.
data ExceptTEq (e :: Type) (m :: Type -> Type) (a :: Type) (x :: ExceptT e m a) (y :: ExceptT e m a) where
    MkExceptTEq ::
        forall {e} {m :: Type -> Type} {a} {x :: ExceptT e m a} {y :: ExceptT e m a}.
        MonadEq m (Either e a) (UnExceptT x) (UnExceptT y) ->
        ExceptTEq e m a x y

type instance MonadEq (ExceptT e m) a x y = ExceptTEq e m a x y
type instance PureOp (ExceptT e m) a x = MkExceptT (PureOp m (Either e a) (Right x))
type instance
    BindOp (ExceptT e m) a b mx k =
        MkExceptT (BindOp m (Either e a) (Either e b) (UnExceptT mx) (ExceptStep @e @m @a @b k))
type instance
    LiftOp (ExceptT e) m a mx =
        MkExceptT (BindOp m a (Either e a) mx (ExceptLiftCont @e @m @a))

instance (LawfulMonad m) => LawfulMonad (ExceptT e m) where
    mPure x = MkExceptT (mPure (Right x))
    mBind (MkExceptT mx) k =
        MkExceptT
            ( mBind
                mx
                ( \res -> case res of
                    Left err -> mPure (Left err)
                    Right val -> runExceptT (k val)
                )
            )
    mRefl @a @x = MkExceptTEq (mRefl @m @(Either e a) @(UnExceptT x))
    mSym @a @x @y (MkExceptTEq eq) =
        MkExceptTEq (mSym @m @(Either e a) @(UnExceptT x) @(UnExceptT y) eq)
    mTrans @a @x @y @z (MkExceptTEq eq1) (MkExceptTEq eq2) =
        MkExceptTEq (mTrans @m @(Either e a) @(UnExceptT x) @(UnExceptT y) @(UnExceptT z) eq1 eq2)
    mBindCongL @a @b @mx @my @k (MkExceptTEq eq) =
        MkExceptTEq
            (mBindCongL @m @(Either e a) @(Either e b) @(UnExceptT mx) @(UnExceptT my) @(ExceptStep @e @m @a @b k) eq)
    mBindCong @a @b @my @f @g mx = case mx of
        MkExceptT inner -> \(MkExceptTEq eq) fg ->
            MkExceptTEq
                ( mBindCong
                    @m
                    @(Either e a)
                    @(Either e b)
                    @(UnExceptT my)
                    @(ExceptStep @e @m @a @b f)
                    @(ExceptStep @e @m @a @b g)
                    inner
                    eq
                    ( \res -> case res of
                        Left err -> mRefl @m @(Either e b) @(PureOp m (Either e b) (Left err))
                        Right val -> case fg val of MkExceptTEq eqK -> eqK
                    )
                )
    mLeftId @a @b @x @k =
        MkExceptTEq (mLeftId @m @(Either e a) @(Either e b) @(Right x) @(ExceptStep @e @m @a @b k))
    mRightId @a mx = case mx of
        MkExceptT inner ->
            MkExceptTEq
                ( mTrans
                    @m
                    @(Either e a)
                    @(BindOp m (Either e a) (Either e a) inner (ExceptStep @e @m @a @a (PureFun (ExceptT e m) a)))
                    @(BindOp m (Either e a) (Either e a) inner (PureFun m (Either e a)))
                    @inner
                    ( mBindCong
                        @m
                        @(Either e a)
                        @(Either e a)
                        @inner
                        @(ExceptStep @e @m @a @a (PureFun (ExceptT e m) a))
                        @(PureFun m (Either e a))
                        inner
                        (mRefl @m @(Either e a) @inner)
                        ( \res -> case res of
                            Left err -> mRefl @m @(Either e a) @(PureOp m (Either e a) (Left err))
                            Right val -> mRefl @m @(Either e a) @(PureOp m (Either e a) (Right val))
                        )
                    )
                    (mRightId @m @(Either e a) inner)
                )
    mAssoc @a @b @c @f @g mx = case mx of
        MkExceptT inner ->
            MkExceptTEq
                ( mTrans
                    @m
                    @(Either e c)
                    @(BindOp m (Either e b) (Either e c) (BindOp m (Either e a) (Either e b) inner (ExceptStep @e @m @a @b f)) (ExceptStep @e @m @b @c g))
                    @(BindOp m (Either e a) (Either e c) inner (BindComp @m @(Either e a) @(Either e b) @(Either e c) (ExceptStep @e @m @a @b f) (ExceptStep @e @m @b @c g)))
                    @(BindOp m (Either e a) (Either e c) inner (ExceptStep @e @m @a @c (BindComp @(ExceptT e m) @a @b @c f g)))
                    ( mAssoc
                        @m
                        @(Either e a)
                        @(Either e b)
                        @(Either e c)
                        @(ExceptStep @e @m @a @b f)
                        @(ExceptStep @e @m @b @c g)
                        inner
                    )
                    ( mBindCong
                        @m
                        @(Either e a)
                        @(Either e c)
                        @inner
                        @(BindComp @m @(Either e a) @(Either e b) @(Either e c) (ExceptStep @e @m @a @b f) (ExceptStep @e @m @b @c g))
                        @(ExceptStep @e @m @a @c (BindComp @(ExceptT e m) @a @b @c f g))
                        inner
                        (mRefl @m @(Either e a) @inner)
                        ( \res -> case res of
                            Left err ->
                                mLeftId @m @(Either e b) @(Either e c) @(Left err) @(ExceptStep @e @m @b @c g)
                            Right val ->
                                mRefl
                                    @m
                                    @(Either e c)
                                    @(BindOp m (Either e b) (Either e c) (UnExceptT (f val)) (ExceptStep @e @m @b @c g))
                        )
                    )
                )

instance LawfulMonadTrans (ExceptT e) where
    tLift mx = MkExceptT (mBind mx (\x -> mPure (Right x)))
    liftReturn @m @a @x =
        MkExceptTEq (mLeftId @m @a @(Either e a) @x @(ExceptLiftCont @e @m @a))
    liftBind @m @a @b @k mx =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e b)
                @(BindOp m b (Either e b) (BindOp m a b mx k) (ExceptLiftCont @e @m @b))
                @(BindOp m a (Either e b) mx (BindComp @m @a @b @(Either e b) k (ExceptLiftCont @e @m @b)))
                @(BindOp m (Either e a) (Either e b) (BindOp m a (Either e a) mx (ExceptLiftCont @e @m @a)) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k)))
                (mAssoc @m @a @b @(Either e b) @k @(ExceptLiftCont @e @m @b) mx)
                ( mSym
                    @m
                    @(Either e b)
                    @(BindOp m (Either e a) (Either e b) (BindOp m a (Either e a) mx (ExceptLiftCont @e @m @a)) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k)))
                    @(BindOp m a (Either e b) mx (BindComp @m @a @b @(Either e b) k (ExceptLiftCont @e @m @b)))
                    ( mTrans
                        @m
                        @(Either e b)
                        @(BindOp m (Either e a) (Either e b) (BindOp m a (Either e a) mx (ExceptLiftCont @e @m @a)) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k)))
                        @(BindOp m a (Either e b) mx (BindComp @m @a @(Either e a) @(Either e b) (ExceptLiftCont @e @m @a) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k))))
                        @(BindOp m a (Either e b) mx (BindComp @m @a @b @(Either e b) k (ExceptLiftCont @e @m @b)))
                        ( mAssoc
                            @m
                            @a
                            @(Either e a)
                            @(Either e b)
                            @(ExceptLiftCont @e @m @a)
                            @(ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k))
                            mx
                        )
                        ( mBindCong
                            @m
                            @a
                            @(Either e b)
                            @mx
                            @(BindComp @m @a @(Either e a) @(Either e b) (ExceptLiftCont @e @m @a) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k)))
                            @(BindComp @m @a @b @(Either e b) k (ExceptLiftCont @e @m @b))
                            mx
                            (mRefl @m @a @mx)
                            ( \x ->
                                mLeftId
                                    @m
                                    @(Either e a)
                                    @(Either e b)
                                    @(Right x)
                                    @(ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k))
                            )
                        )
                    )
                )
            )

-- | Abort computation with error @err@.
throwE :: forall e m a. (LawfulMonad m) => e -> ExceptT e m a
throwE err = MkExceptT (mPure (Left err))

-- | Handle an error raised by an 'ExceptT' computation.
catchE :: forall e m a. (LawfulMonad m) => ExceptT e m a -> (e -> ExceptT e m a) -> ExceptT e m a
catchE (MkExceptT mx) h =
    MkExceptT
        ( mBind
            mx
            ( \res -> case res of
                Left err -> runExceptT (h err)
                Right val -> mPure (Right val)
            )
        )

-- | Map a structured error transformation @f :: e -> e'@ over an 'ExceptT' computation.
withExceptT :: forall e e' m a. (LawfulMonad m) => (e -> e') -> ExceptT e m a -> ExceptT e' m a
withExceptT f (MkExceptT mx) =
    MkExceptT
        ( mBind
            mx
            ( \res -> case res of
                Left err -> mPure (Left (f err))
                Right val -> mPure (Right val)
            )
        )

-- | Lift a 'Maybe' into 'ExceptT', attaching structured error @err@ on 'Nothing'.
noteExceptT :: forall e m a. (LawfulMonad m) => e -> Maybe a -> ExceptT e m a
noteExceptT err Nothing = throwE err
noteExceptT _ (Just x) = mPure x

-- | Lift a pure 'Either' value directly into 'ExceptT'.
hoistEither :: forall e m a. (LawfulMonad m) => Either e a -> ExceptT e m a
hoistEither res = MkExceptT (mPure res)

-- | Lift a 'Dec' decision into 'ExceptT', failing with structured error @err@ on 'No'.
decExceptT :: forall e m p. (LawfulMonad m) => e -> Dec p -> ExceptT e m p
decExceptT err (No _) = throwE err
decExceptT _ (Yes pf) = mPure pf

-- | Guard a boolean condition inside 'ExceptT', failing with structured error @err@ when 'False'.
guardExceptT :: forall e m. (LawfulMonad m) => e -> Bool -> ExceptT e m ()
guardExceptT err False = throwE err
guardExceptT _ True = mPure ()

-- | Eliminate an 'ExceptT' computation into the underlying monad @m@.
exceptT :: forall e m a b. (LawfulMonad m) => (e -> m b) -> (a -> m b) -> ExceptT e m a -> m b
exceptT onErr onOk (MkExceptT mx) =
    mBind mx (\res -> case res of Left err -> onErr err; Right val -> onOk val)

-- | Type-level bridge for 'throwE'.
type ThrowOp :: forall (e :: Type) (m :: Type -> Type) (a :: Type). e -> ExceptT e m a
type ThrowOp @e @m @a err = MkExceptT (PureOp m (Either e a) (Left err))

-- | Type-level 'Either' case split for 'catchE'.
type family
    RunCatchStep
        (m :: Type -> Type)
        (e :: Type)
        (a :: Type)
        (h :: e %U -> ExceptT e m a)
        (res :: Either e a) ::
        m (Either e a)
    where
    RunCatchStep m e a h (Left err) = UnExceptT (h err)
    RunCatchStep m e a _ (Right val) = PureOp m (Either e a) (Right val)

-- | Type-level lambda wrapping 'RunCatchStep'.
type CatchStep ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type).
    (e %U -> ExceptT e m a) -> Either e a %U -> m (Either e a)
type CatchStep @e @m @a h = \res -> RunCatchStep m e a h res

-- | Type-level bridge for 'catchE'.
type CatchOp ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type).
    ExceptT e m a -> (e %U -> ExceptT e m a) -> ExceptT e m a
type CatchOp @e @m @a mx h =
    MkExceptT (BindOp m (Either e a) (Either e a) (UnExceptT mx) (CatchStep @e @m @a h))

-- | Type-level nested catch handler @\err -> catchE (h1 err) h2@.
type CatchComp ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type).
    (e %U -> ExceptT e m a) -> (e %U -> ExceptT e m a) -> e %U -> ExceptT e m a
type CatchComp @e @m @a h1 h2 = \err -> CatchOp @e @m @a (h1 err) h2

-- | Exception law: @throwE err >>= k == throwE err@.
throwBind ::
    forall e m a b (k :: a %U -> ExceptT e m b).
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e m)
        b
        (BindOp (ExceptT e m) a b (ThrowOp @e @m @a err) k)
        (ThrowOp @e @m @b err)
throwBind err =
    MkExceptTEq (mLeftId @m @(Either e a) @(Either e b) @(Left err) @(ExceptStep @e @m @a @b k))

-- | Exception law: @catchE (pure x) h == pure x@.
catchPure ::
    forall e m a (h :: e %U -> ExceptT e m a).
    (LawfulMonad m) =>
    foreach (x :: a) ->
    MonadEq
        (ExceptT e m)
        a
        (CatchOp @e @m @a (PureOp (ExceptT e m) a x) h)
        (PureOp (ExceptT e m) a x)
catchPure x =
    MkExceptTEq (mLeftId @m @(Either e a) @(Either e a) @(Right x) @(CatchStep @e @m @a h))

-- | Exception law: @catchE (throwE err) h == h err@.
catchThrow ::
    forall e m a (h :: e %U -> ExceptT e m a).
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e m)
        a
        (CatchOp @e @m @a (ThrowOp @e @m @a err) h)
        (h err)
catchThrow err =
    MkExceptTEq (mLeftId @m @(Either e a) @(Either e a) @(Left err) @(CatchStep @e @m @a h))

-- | Exception law: @catchE (catchE mx h1) h2 == catchE mx (\err -> catchE (h1 err) h2)@.
catchAssoc ::
    forall e m a (h1 :: e %U -> ExceptT e m a) (h2 :: e %U -> ExceptT e m a).
    (LawfulMonad m) =>
    foreach (mx :: ExceptT e m a) ->
    MonadEq
        (ExceptT e m)
        a
        (CatchOp @e @m @a (CatchOp @e @m @a mx h1) h2)
        (CatchOp @e @m @a mx (CatchComp @e @m @a h1 h2))
catchAssoc mx = case mx of
    MkExceptT inner ->
        MkExceptTEq
            ( mTrans
                @m
                @(Either e a)
                @(BindOp m (Either e a) (Either e a) (BindOp m (Either e a) (Either e a) inner (CatchStep @e @m @a h1)) (CatchStep @e @m @a h2))
                @(BindOp m (Either e a) (Either e a) inner (BindComp @m @(Either e a) @(Either e a) @(Either e a) (CatchStep @e @m @a h1) (CatchStep @e @m @a h2)))
                @(BindOp m (Either e a) (Either e a) inner (CatchStep @e @m @a (CatchComp @e @m @a h1 h2)))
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
                    @(CatchStep @e @m @a (CatchComp @e @m @a h1 h2))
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

-- | Type-level 'Either' case split for 'withExceptT'.
type RunWithExceptStep ::
    forall {mf :: Matchability}.
    forall (m :: Type -> Type) (e :: Type) (e' :: Type) (a :: Type) ->
    (e %mf -> e') ->
    Either e a ->
    m (Either e' a)
type family RunWithExceptStep m e e' a f res where
    RunWithExceptStep m e e' a f (Left err) = PureOp m (Either e' a) (Left (f err))
    RunWithExceptStep m e e' a _ (Right val) = PureOp m (Either e' a) (Right val)

-- | Type-level lambda wrapping 'RunWithExceptStep'.
type WithExceptStep ::
    forall {mf :: Matchability} (e :: Type) (e' :: Type) (m :: Type -> Type) (a :: Type).
    (e %mf -> e') -> Either e a %U -> m (Either e' a)
type WithExceptStep @e @e' @m @a f = \res -> RunWithExceptStep m e e' a f res

-- | Type-level bridge for 'withExceptT'.
type WithExceptOp ::
    forall {mf :: Matchability} (e :: Type) (e' :: Type) (m :: Type -> Type) (a :: Type).
    (e %mf -> e') -> ExceptT e m a -> ExceptT e' m a
type WithExceptOp @e @e' @m @a f mx =
    MkExceptT (BindOp m (Either e a) (Either e' a) (UnExceptT mx) (WithExceptStep @e @e' @m @a f))

-- | Type-level identity function on error type @e@ for 'withExceptId'.
type ErrorId :: forall (e :: Type). e %U -> e
type ErrorId @e = \err -> err

-- | Type-level composition of error transformations for 'withExceptComp'.
type ErrorComp ::
    forall {mf :: Matchability} {mg :: Matchability} (e :: Type) (e1 :: Type) (e2 :: Type).
    (e1 %mg -> e2) -> (e %mf -> e1) -> e %U -> e2
type ErrorComp @e @e1 @e2 g f = \err -> g (f err)

-- | Type-level conversion from 'Maybe' to 'Either' with error @err@.
type family NoteEither (e :: Type) (a :: Type) (err :: e) (mx :: Maybe a) :: Either e a where
    NoteEither e a err Nothing = Left err
    NoteEither e a _ (Just x) = Right x

-- | Type-level bridge for 'noteExceptT'.
type NoteExceptOp :: forall (e :: Type) (m :: Type -> Type) (a :: Type). e -> Maybe a -> ExceptT e m a
type NoteExceptOp @e @m @a err mx = MkExceptT (PureOp m (Either e a) (NoteEither e a err mx))

-- | Type-level bridge for 'hoistEither'.
type HoistEitherOp :: forall (e :: Type) (m :: Type -> Type) (a :: Type). Either e a -> ExceptT e m a
type HoistEitherOp @e @m @a res = MkExceptT (PureOp m (Either e a) res)

-- | Structured-error law: @withExceptT f (pure x) == pure x@.
withExceptPure ::
    forall {mf :: Matchability} e e' m a (f :: e %mf -> e').
    (LawfulMonad m) =>
    foreach (x :: a) ->
    MonadEq
        (ExceptT e' m)
        a
        (WithExceptOp @e @e' @m @a f (PureOp (ExceptT e m) a x))
        (PureOp (ExceptT e' m) a x)
withExceptPure x =
    MkExceptTEq (mLeftId @m @(Either e a) @(Either e' a) @(Right x) @(WithExceptStep @e @e' @m @a f))

-- | Structured-error law: @withExceptT f (throwE err) == throwE (f err)@.
withExceptThrow ::
    forall {mf :: Matchability} e e' m a (f :: e %mf -> e').
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e' m)
        a
        (WithExceptOp @e @e' @m @a f (ThrowOp @e @m @a err))
        (ThrowOp @e' @m @a (f err))
withExceptThrow err =
    MkExceptTEq (mLeftId @m @(Either e a) @(Either e' a) @(Left err) @(WithExceptStep @e @e' @m @a f))

-- | Structured-error functor identity law: @withExceptT id mx == mx@.
withExceptId ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (mx :: ExceptT e m a) ->
    MonadEq
        (ExceptT e m)
        a
        (WithExceptOp @e @e @m @a (ErrorId @e) mx)
        mx
withExceptId mx = case mx of
    MkExceptT inner ->
        MkExceptTEq
            ( mTrans
                @m
                @(Either e a)
                @(BindOp m (Either e a) (Either e a) inner (WithExceptStep @e @e @m @a (ErrorId @e)))
                @(BindOp m (Either e a) (Either e a) inner (PureFun m (Either e a)))
                @inner
                ( mBindCong
                    @m
                    @(Either e a)
                    @(Either e a)
                    @inner
                    @(WithExceptStep @e @e @m @a (ErrorId @e))
                    @(PureFun m (Either e a))
                    inner
                    (mRefl @m @(Either e a) @inner)
                    ( \res -> case res of
                        Left err -> mRefl @m @(Either e a) @(PureOp m (Either e a) (Left err))
                        Right val -> mRefl @m @(Either e a) @(PureOp m (Either e a) (Right val))
                    )
                )
                (mRightId @m @(Either e a) inner)
            )

-- | Structured-error functor composition law: @withExceptT g (withExceptT f mx) == withExceptT (g . f) mx@.
withExceptComp ::
    forall {mf :: Matchability} {mg :: Matchability} e e1 e2 m a (f :: e %mf -> e1) (g :: e1 %mg -> e2).
    (LawfulMonad m) =>
    foreach (mx :: ExceptT e m a) ->
    MonadEq
        (ExceptT e2 m)
        a
        (WithExceptOp @e1 @e2 @m @a g (WithExceptOp @e @e1 @m @a f mx))
        (WithExceptOp @e @e2 @m @a (ErrorComp @e @e1 @e2 g f) mx)
withExceptComp mx = case mx of
    MkExceptT inner ->
        MkExceptTEq
            ( mTrans
                @m
                @(Either e2 a)
                @(BindOp m (Either e1 a) (Either e2 a) (BindOp m (Either e a) (Either e1 a) inner (WithExceptStep @e @e1 @m @a f)) (WithExceptStep @e1 @e2 @m @a g))
                @(BindOp m (Either e a) (Either e2 a) inner (BindComp @m @(Either e a) @(Either e1 a) @(Either e2 a) (WithExceptStep @e @e1 @m @a f) (WithExceptStep @e1 @e2 @m @a g)))
                @(BindOp m (Either e a) (Either e2 a) inner (WithExceptStep @e @e2 @m @a (ErrorComp @e @e1 @e2 g f)))
                ( mAssoc
                    @m
                    @(Either e a)
                    @(Either e1 a)
                    @(Either e2 a)
                    @(WithExceptStep @e @e1 @m @a f)
                    @(WithExceptStep @e1 @e2 @m @a g)
                    inner
                )
                ( mBindCong
                    @m
                    @(Either e a)
                    @(Either e2 a)
                    @inner
                    @(BindComp @m @(Either e a) @(Either e1 a) @(Either e2 a) (WithExceptStep @e @e1 @m @a f) (WithExceptStep @e1 @e2 @m @a g))
                    @(WithExceptStep @e @e2 @m @a (ErrorComp @e @e1 @e2 g f))
                    inner
                    (mRefl @m @(Either e a) @inner)
                    ( \res -> case res of
                        Left err ->
                            mLeftId @m @(Either e1 a) @(Either e2 a) @(Left (f err)) @(WithExceptStep @e1 @e2 @m @a g)
                        Right val ->
                            mLeftId @m @(Either e1 a) @(Either e2 a) @(Right val) @(WithExceptStep @e1 @e2 @m @a g)
                    )
                )
            )

-- | Lifting 'Nothing' with 'noteExceptT' equals 'throwE'.
noteExceptNothing ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e m)
        a
        (NoteExceptOp @e @m @a err Nothing)
        (ThrowOp @e @m @a err)
noteExceptNothing err =
    MkExceptTEq (mRefl @m @(Either e a) @(PureOp m (Either e a) (Left err)))

-- | Lifting 'Just' with 'noteExceptT' equals 'mPure'.
noteExceptJust ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (err :: e) ->
    foreach (x :: a) ->
    MonadEq
        (ExceptT e m)
        a
        (NoteExceptOp @e @m @a err (Just x))
        (PureOp (ExceptT e m) a x)
noteExceptJust _ x =
    MkExceptTEq (mRefl @m @(Either e a) @(PureOp m (Either e a) (Right x)))

-- | Hoisting 'Left' equals 'throwE'.
hoistEitherLeft ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e m)
        a
        (HoistEitherOp @e @m @a (Left err))
        (ThrowOp @e @m @a err)
hoistEitherLeft err =
    MkExceptTEq (mRefl @m @(Either e a) @(PureOp m (Either e a) (Left err)))

-- | Hoisting 'Right' equals 'mPure'.
hoistEitherRight ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (x :: a) ->
    MonadEq
        (ExceptT e m)
        a
        (HoistEitherOp @e @m @a (Right x))
        (PureOp (ExceptT e m) a x)
hoistEitherRight x =
    MkExceptTEq (mRefl @m @(Either e a) @(PureOp m (Either e a) (Right x)))
