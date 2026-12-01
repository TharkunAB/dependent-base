{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Verified reader monad transformer ('ReaderT') with FunExt-free pointwise
monad laws, transformer lifting laws, and Reader algebraic laws ('localId',
'localComp', 'askLocal', 'askBindDrop').
-}
module Control.Monad.Trans.Reader.Dependent (
    -- * ReaderT type and equivalence
    ReaderT (..),
    runReaderT,
    UnReaderT,
    ReaderTEq (..),
    ReaderStep,

    -- * Reader operations and type-level bridges
    ask,
    asks,
    local,
    AskOp,
    LocalOp,
    ConstCont,

    -- * Verified Reader algebraic laws
    localId,
    localComp,
    askLocal,
    askBindDrop,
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
import Data.Category.Dependent (CompFun)
import Data.Function.Dependent (id (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude ()

-- | Reader monad transformer threading a read-only environment @r@ over monad @m@.
data ReaderT (r :: Type) (m :: Type -> Type) (a :: Type) = MkReaderT (r -> m a)

-- | Execute a 'ReaderT' computation against environment @r@.
runReaderT :: forall r m a. ReaderT r m a -> r -> m a
runReaderT (MkReaderT f) = f

-- | Type-level projection of the function inside 'ReaderT'.
type family UnReaderT (x :: ReaderT r m a) :: r %U -> m a where
    UnReaderT (MkReaderT f) = f

-- | Pointwise setoid equivalence on 'ReaderT' computations (no FunExt axiom).
data ReaderTEq (r :: Type) (m :: Type -> Type) (a :: Type) (x :: ReaderT r m a) (y :: ReaderT r m a) where
    MkReaderTEq ::
        forall {r} {m :: Type -> Type} {a} {x :: ReaderT r m a} {y :: ReaderT r m a}.
        (foreach (env :: r) -> MonadEq m a (UnReaderT x env) (UnReaderT y env)) ->
        ReaderTEq r m a x y

-- | Type-level continuation passing environment @env@ into each 'ReaderT' result.
type ReaderStep ::
    forall (r :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> ReaderT r m b) -> r -> a %U -> m b
type ReaderStep @r @m @a @b k env = \x -> UnReaderT (k x) env

type instance MonadEq (ReaderT r m) a x y = ReaderTEq r m a x y
type instance PureOp (ReaderT r m) a x = MkReaderT (\_ -> PureOp m a x)
type instance
    BindOp (ReaderT r m) a b mx k =
        MkReaderT (\env -> BindOp m a b (UnReaderT mx env) (ReaderStep @r @m @a @b k env))
type instance LiftOp (ReaderT r) m a mx = MkReaderT (\_ -> mx)

instance (LawfulMonad m) => LawfulMonad (ReaderT r m) where
    mPure x = MkReaderT (\_ -> mPure x)
    mBind (MkReaderT f) k = MkReaderT (\env -> mBind (f env) (\x -> runReaderT (k x) env))
    mRefl @a @x = MkReaderTEq (\env -> mRefl @m @a @(UnReaderT x env))
    mSym @a @x @y (MkReaderTEq eq) =
        MkReaderTEq (\env -> mSym @m @a @(UnReaderT x env) @(UnReaderT y env) (eq env))
    mTrans @a @x @y @z (MkReaderTEq eq1) (MkReaderTEq eq2) =
        MkReaderTEq (\env -> mTrans @m @a @(UnReaderT x env) @(UnReaderT y env) @(UnReaderT z env) (eq1 env) (eq2 env))
    mBindCongL @a @b @mx @my @k (MkReaderTEq eq) =
        MkReaderTEq
            (\env -> mBindCongL @m @a @b @(UnReaderT mx env) @(UnReaderT my env) @(ReaderStep @r @m @a @b k env) (eq env))
    mBindCong @a @b @my @f @g mx = case mx of
        MkReaderT fn -> \(MkReaderTEq eq) fg ->
            MkReaderTEq
                ( \env ->
                    mBindCong
                        @m
                        @a
                        @b
                        @(UnReaderT my env)
                        @(ReaderStep @r @m @a @b f env)
                        @(ReaderStep @r @m @a @b g env)
                        (fn env)
                        (eq env)
                        (\x -> case fg x of MkReaderTEq eqK -> eqK env)
                )
    mLeftId @a @b @x @k =
        MkReaderTEq (\env -> mLeftId @m @a @b @x @(ReaderStep @r @m @a @b k env))
    mRightId @a mx = case mx of
        MkReaderT fn ->
            MkReaderTEq
                ( \env ->
                    mTrans
                        @m
                        @a
                        @(BindOp m a a (fn env) (ReaderStep @r @m @a @a (PureFun (ReaderT r m) a) env))
                        @(BindOp m a a (fn env) (PureFun m a))
                        @(fn env)
                        ( mBindCong
                            @m
                            @a
                            @a
                            @(fn env)
                            @(ReaderStep @r @m @a @a (PureFun (ReaderT r m) a) env)
                            @(PureFun m a)
                            (fn env)
                            (mRefl @m @a @(fn env))
                            (\x -> mRefl @m @a @(PureOp m a x))
                        )
                        (mRightId @m @a (fn env))
                )
    mAssoc @a @b @c @f @g mx = case mx of
        MkReaderT fn ->
            MkReaderTEq
                ( \env ->
                    mTrans
                        @m
                        @c
                        @(BindOp m b c (BindOp m a b (fn env) (ReaderStep @r @m @a @b f env)) (ReaderStep @r @m @b @c g env))
                        @(BindOp m a c (fn env) (BindComp @m @a @b @c (ReaderStep @r @m @a @b f env) (ReaderStep @r @m @b @c g env)))
                        @(BindOp m a c (fn env) (ReaderStep @r @m @a @c (BindComp @(ReaderT r m) @a @b @c f g) env))
                        (mAssoc @m @a @b @c @(ReaderStep @r @m @a @b f env) @(ReaderStep @r @m @b @c g env) (fn env))
                        ( mBindCong
                            @m
                            @a
                            @c
                            @(fn env)
                            @(BindComp @m @a @b @c (ReaderStep @r @m @a @b f env) (ReaderStep @r @m @b @c g env))
                            @(ReaderStep @r @m @a @c (BindComp @(ReaderT r m) @a @b @c f g) env)
                            (fn env)
                            (mRefl @m @a @(fn env))
                            (\x -> mRefl @m @c @(BindOp m b c (UnReaderT (f x) env) (ReaderStep @r @m @b @c g env)))
                        )
                )

instance LawfulMonadTrans (ReaderT r) where
    tLift mx = MkReaderT (\_ -> mx)
    liftReturn @m @a @x = MkReaderTEq (\_ -> mRefl @m @a @(PureOp m a x))
    liftBind @m @a @b @k mx =
        MkReaderTEq
            ( \env ->
                mBindCong
                    @m
                    @a
                    @b
                    @mx
                    @k
                    @(ReaderStep @r @m @a @b (LiftComp @(ReaderT r) @m @a @b k) env)
                    mx
                    (mRefl @m @a @mx)
                    (\x -> mRefl @m @b @(k x))
            )

-- | Read the current environment.
ask :: forall r m. (LawfulMonad m) => ReaderT r m r
ask = MkReaderT mPure

-- | Project a value from the current environment.
asks :: forall r m a. (LawfulMonad m) => (r -> a) -> ReaderT r m a
asks f = MkReaderT (\env -> mPure (f env))

-- | Run a 'ReaderT' computation under a modified environment.
local :: forall r m a. (r -> r) -> ReaderT r m a -> ReaderT r m a
local f (MkReaderT g) = MkReaderT (\env -> g (f env))

-- | Type-level bridge for 'ask'.
type AskOp :: forall (r :: Type) (m :: Type -> Type). ReaderT r m r
type AskOp @r @m = MkReaderT (\env -> PureOp m r env)

-- | Type-level bridge for 'local'.
type LocalOp ::
    forall (r :: Type) (m :: Type -> Type) (a :: Type).
    (r %U -> r) -> ReaderT r m a -> ReaderT r m a
type LocalOp @r @m @a f mx = MkReaderT (\env -> UnReaderT mx (f env))

-- | Constant continuation ignoring its input.
type ConstCont :: forall (a :: Type) (b :: Type). b -> a %U -> b
type ConstCont @a @b y = \_ -> y

-- | Reader law: @local id mx == mx@.
localId ::
    forall r m a (mx :: ReaderT r m a).
    (LawfulMonad m) =>
    MonadEq (ReaderT r m) a (LocalOp @r @m @a id mx) mx
localId = MkReaderTEq (\env -> mRefl @m @a @(UnReaderT mx env))

-- | Reader law: @local f (local g mx) == local (g . f) mx@.
localComp ::
    forall r m a (f :: r %U -> r) (g :: r %U -> r) (mx :: ReaderT r m a).
    (LawfulMonad m) =>
    MonadEq (ReaderT r m) a (LocalOp @r @m @a f (LocalOp @r @m @a g mx)) (LocalOp @r @m @a (CompFun g f) mx)
localComp = MkReaderTEq (\env -> mRefl @m @a @(UnReaderT mx (g (f env))))

-- | Type-level map over 'ask': @\x -> PureOp (ReaderT r m) r (f x)@.
type AskMapCont :: forall (r :: Type) (m :: Type -> Type). (r %U -> r) -> r %U -> ReaderT r m r
type AskMapCont @r @m f = \x -> PureOp (ReaderT r m) r (f x)

-- | Reader law: @local f ask == ask >>= (pure . f)@.
askLocal ::
    forall r m (f :: r %U -> r).
    (LawfulMonad m) =>
    MonadEq
        (ReaderT r m)
        r
        (LocalOp @r @m @r f (AskOp @r @m))
        (BindOp (ReaderT r m) r r (AskOp @r @m) (AskMapCont @r @m f))
askLocal =
    MkReaderTEq
        ( \env ->
            mSym
                @m
                @r
                @(BindOp m r r (PureOp m r env) (ReaderStep @r @m @r @r (AskMapCont @r @m f) env))
                @(PureOp m r (f env))
                (mLeftId @m @r @r @env @(ReaderStep @r @m @r @r (AskMapCont @r @m f) env))
        )

-- | Reader law: @ask >>= (\_ -> mx) == mx@.
askBindDrop ::
    forall r m a (mx :: ReaderT r m a).
    (LawfulMonad m) =>
    MonadEq
        (ReaderT r m)
        a
        (BindOp (ReaderT r m) r a (AskOp @r @m) (ConstCont @r @(ReaderT r m a) mx))
        mx
askBindDrop =
    MkReaderTEq
        ( \env ->
            mLeftId @m @r @a @env @(ReaderStep @r @m @r @a (ConstCont @r @(ReaderT r m a) mx) env)
        )
