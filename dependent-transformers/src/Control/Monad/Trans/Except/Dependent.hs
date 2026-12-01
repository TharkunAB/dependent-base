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
    ThrowOp,
    RunCatchStep,
    CatchStep,
    CatchOp,

    -- * Verified exception algebraic laws
    throwBind,
    catchPure,
    catchThrow,
    catchAssoc,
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
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude (Either (..))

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
