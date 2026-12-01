{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Verified identity monad transformer ('IdentityT') preserving all
'LawfulMonad' laws and satisfying both 'LawfulMonadTrans' lifting laws.
-}
module Control.Monad.Trans.Identity.Dependent (
    IdentityT (..),
    runIdentityT,
    UnIdentityT,
    IdentityTEq (..),
    IdentityStep,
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
import Prelude ()

-- | Identity monad transformer wrapping a computation in monad @m@.
data IdentityT (m :: Type -> Type) (a :: Type) = MkIdentityT (m a)

-- | Unwrap an 'IdentityT' computation.
runIdentityT :: forall m a. IdentityT m a -> m a
runIdentityT (MkIdentityT mx) = mx

-- | Type-level projection of 'IdentityT'.
type family UnIdentityT (x :: IdentityT m a) :: m a where
    UnIdentityT (MkIdentityT mx) = mx

-- | Setoid equivalence lifted through 'IdentityT'.
data IdentityTEq (m :: Type -> Type) (a :: Type) (x :: IdentityT m a) (y :: IdentityT m a) where
    MkIdentityTEq ::
        forall {m :: Type -> Type} {a} {x :: IdentityT m a} {y :: IdentityT m a}.
        MonadEq m a (UnIdentityT x) (UnIdentityT y) ->
        IdentityTEq m a x y

-- | Type-level continuation unwrapping 'IdentityT' results.
type IdentityStep ::
    forall (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> IdentityT m b) -> a %U -> m b
type IdentityStep @m @a @b k = \x -> UnIdentityT (k x)

type instance MonadEq (IdentityT m) a x y = IdentityTEq m a x y
type instance PureOp (IdentityT m) a x = MkIdentityT (PureOp m a x)
type instance
    BindOp (IdentityT m) a b mx k =
        MkIdentityT (BindOp m a b (UnIdentityT mx) (IdentityStep @m @a @b k))
type instance LiftOp IdentityT m a mx = MkIdentityT mx

instance (LawfulMonad m) => LawfulMonad (IdentityT m) where
    mPure x = MkIdentityT (mPure x)
    mBind (MkIdentityT mx) k = MkIdentityT (mBind mx (\x -> runIdentityT (k x)))
    mRefl @a @x = MkIdentityTEq (mRefl @m @a @(UnIdentityT x))
    mSym @a @x @y (MkIdentityTEq eq) =
        MkIdentityTEq (mSym @m @a @(UnIdentityT x) @(UnIdentityT y) eq)
    mTrans @a @x @y @z (MkIdentityTEq eq1) (MkIdentityTEq eq2) =
        MkIdentityTEq (mTrans @m @a @(UnIdentityT x) @(UnIdentityT y) @(UnIdentityT z) eq1 eq2)
    mBindCongL @a @b @mx @my @k (MkIdentityTEq eq) =
        MkIdentityTEq (mBindCongL @m @a @b @(UnIdentityT mx) @(UnIdentityT my) @(IdentityStep @m @a @b k) eq)
    mBindCong @a @b @my @f @g mx = case mx of
        MkIdentityT inner -> \(MkIdentityTEq eq) fg ->
            MkIdentityTEq
                ( mBindCong
                    @m
                    @a
                    @b
                    @(UnIdentityT my)
                    @(IdentityStep @m @a @b f)
                    @(IdentityStep @m @a @b g)
                    inner
                    eq
                    (\x -> case fg x of MkIdentityTEq eqK -> eqK)
                )
    mLeftId @a @b @x @k =
        MkIdentityTEq (mLeftId @m @a @b @x @(IdentityStep @m @a @b k))
    mRightId @a mx = case mx of
        MkIdentityT inner ->
            MkIdentityTEq
                ( mTrans
                    @m
                    @a
                    @(BindOp m a a inner (IdentityStep @m @a @a (PureFun (IdentityT m) a)))
                    @(BindOp m a a inner (PureFun m a))
                    @inner
                    ( mBindCong
                        @m
                        @a
                        @a
                        @inner
                        @(IdentityStep @m @a @a (PureFun (IdentityT m) a))
                        @(PureFun m a)
                        inner
                        (mRefl @m @a @inner)
                        (\x -> mRefl @m @a @(PureOp m a x))
                    )
                    (mRightId @m @a inner)
                )
    mAssoc @a @b @c @f @g mx = case mx of
        MkIdentityT inner ->
            MkIdentityTEq
                ( mTrans
                    @m
                    @c
                    @(BindOp m b c (BindOp m a b inner (IdentityStep @m @a @b f)) (IdentityStep @m @b @c g))
                    @(BindOp m a c inner (BindComp @m @a @b @c (IdentityStep @m @a @b f) (IdentityStep @m @b @c g)))
                    @(BindOp m a c inner (IdentityStep @m @a @c (BindComp @(IdentityT m) @a @b @c f g)))
                    (mAssoc @m @a @b @c @(IdentityStep @m @a @b f) @(IdentityStep @m @b @c g) inner)
                    ( mBindCong
                        @m
                        @a
                        @c
                        @inner
                        @(BindComp @m @a @b @c (IdentityStep @m @a @b f) (IdentityStep @m @b @c g))
                        @(IdentityStep @m @a @c (BindComp @(IdentityT m) @a @b @c f g))
                        inner
                        (mRefl @m @a @inner)
                        (\x -> mRefl @m @c @(BindOp m b c (UnIdentityT (f x)) (IdentityStep @m @b @c g)))
                    )
                )

instance LawfulMonadTrans IdentityT where
    tLift = MkIdentityT
    liftReturn @m @a @x = MkIdentityTEq (mRefl @m @a @(PureOp m a x))
    liftBind @m @a @b @k mx =
        MkIdentityTEq
            ( mBindCong
                @m
                @a
                @b
                @mx
                @k
                @(IdentityStep @m @a @b (LiftComp @IdentityT @m @a @b k))
                mx
                (mRefl @m @a @mx)
                (\x -> mRefl @m @b @(k x))
            )
