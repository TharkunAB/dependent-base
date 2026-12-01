{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | FunExt-free setoid-enriched monad ('LawfulMonad') and monad transformer
('LawfulMonadTrans') law interfaces, together with canonical verified instances
for 'Identity', 'Maybe', and 'Either'.
-}
module Control.Monad.Lawful.Dependent (
    -- * Type-level monad and transformer operation bridges
    MonadEq,
    PureOp,
    BindOp,
    LiftOp,
    PureFun,
    BindComp,
    LiftComp,

    -- * Lawful monad and transformer classes
    LawfulMonad (..),
    LawfulMonadTrans (..),
    mMap,
    mSeq,
    mJoin,
    mAp,

    -- * Canonical base monads
    Identity (..),
    runIdentity,
    UnIdentity,
    BindMaybe,
    BindEither,
) where

import Data.Kind (Type)
import Data.Type.Equality.Dependent (U, sym, trans, (:~:) (Refl))
import Prelude (Either (..), Maybe (..))

{- Note [FunExt-free setoid monad and transformer laws]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Without a function extensionality axiom, computations carrying functions such
as @ReaderT r m a@ and @StateT s m a@ cannot be equated by propositional
equality @(:~:)@. Following the setoid design of "Data.Category.Dependent",
each monad @m@ supplies an open equivalence family 'MonadEq' together with
type-level bridges 'PureOp' and 'BindOp' (and 'LiftOp' for transformers).

Base monads ('Identity', 'Maybe', 'Either e') instantiate 'MonadEq' with
propositional equality @(:~:)@, while transformers lift the inner monad's
'MonadEq' pointwise across environment/state parameters. Congruence
('mBindCong') discharges beta/eta conversions between pointwise-equal type
lambdas without any extensionality axiom, so arbitrary transformer stacks
automatically inherit verified 'LawfulMonad' instances.
-}

-- | Setoid equivalence relation on computations in monad @m@.
type family MonadEq (m :: Type -> Type) (a :: Type) (x :: m a) (y :: m a) :: Type

-- | Type-level bridge for 'mPure' in monad @m@.
type family PureOp (m :: Type -> Type) (a :: Type) (x :: a) :: m a

-- | Type-level bridge for 'mBind' in monad @m@.
type family BindOp (m :: Type -> Type) (a :: Type) (b :: Type) (mx :: m a) (k :: a %U -> m b) :: m b

-- | Type-level bridge for 'tLift' in monad transformer @t@.
type family LiftOp (t :: (Type -> Type) -> Type -> Type) (m :: Type -> Type) (a :: Type) (mx :: m a) :: t m a

-- | Type-level lambda @\x -> PureOp m a x@ for the right-identity monad law.
type PureFun :: forall (m :: Type -> Type) -> forall (a :: Type) -> a %U -> m a
type PureFun m a = \x -> PureOp m a x

-- | Type-level Kleisli continuation @\x -> BindOp m b c (f x) g@ for associativity.
type BindComp ::
    forall (m :: Type -> Type) (a :: Type) (b :: Type) (c :: Type).
    (a %U -> m b) -> (b %U -> m c) -> a %U -> m c
type BindComp @m @a @b @c f g = \x -> BindOp m b c (f x) g

-- | Type-level lifted continuation @\x -> LiftOp t m b (k x)@ for 'liftBind'.
type LiftComp ::
    forall (t :: (Type -> Type) -> Type -> Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> m b) -> a %U -> t m b
type LiftComp @t @m @a @b k = \x -> LiftOp t m b (k x)

-- | Setoid-enriched monad equipped with verified identity, associativity, and congruence laws.
class LawfulMonad (m :: Type -> Type) where
    -- | Inject a pure value into @m@.
    mPure :: forall a. a -> m a

    -- | Sequentially compose a computation with a continuation in @m@.
    mBind :: forall a b. m a -> (a -> m b) -> m b

    -- | Reflexivity of 'MonadEq'.
    mRefl :: forall a (x :: m a). MonadEq m a x x

    -- | Symmetry of 'MonadEq'.
    mSym :: forall a (x :: m a) (y :: m a). MonadEq m a x y -> MonadEq m a y x

    -- | Transitivity of 'MonadEq'.
    mTrans ::
        forall a (x :: m a) (y :: m a) (z :: m a).
        MonadEq m a x y ->
        MonadEq m a y z ->
        MonadEq m a x z

    -- | Left congruence of 'BindOp' with erased scrutinees: @mx == my ==> (mx >>= k) == (my >>= k)@.
    mBindCongL ::
        forall a b (mx :: m a) (my :: m a) (k :: a %U -> m b).
        MonadEq m a mx my ->
        MonadEq m b (BindOp m a b mx k) (BindOp m a b my k)

    -- | Congruence of 'BindOp' in both the scrutinised computation and pointwise-equal continuations.
    mBindCong ::
        forall a b (my :: m a) (f :: a %U -> m b) (g :: a %U -> m b).
        foreach (mx :: m a) ->
        MonadEq m a mx my ->
        (foreach (x :: a) -> MonadEq m b (f x) (g x)) ->
        MonadEq m b (BindOp m a b mx f) (BindOp m a b my g)

    -- | Left identity law: @mPure x >>= k == k x@.
    mLeftId ::
        forall a b (x :: a) (k :: a %U -> m b).
        MonadEq m b (BindOp m a b (PureOp m a x) k) (k x)

    -- | Right identity law: @mx >>= mPure == mx@.
    mRightId ::
        forall a.
        foreach (mx :: m a) ->
        MonadEq m a (BindOp m a a mx (PureFun m a)) mx

    -- | Associativity law: @(mx >>= f) >>= g == mx >>= (\x -> f x >>= g)@.
    mAssoc ::
        forall a b c (f :: a %U -> m b) (g :: b %U -> m c).
        foreach (mx :: m a) ->
        MonadEq m c (BindOp m b c (BindOp m a b mx f) g) (BindOp m a c mx (BindComp @m @a @b @c f g))

-- | Monad transformer equipped with verified Moggi / Liang-Hudak-Jones lifting laws.
class LawfulMonadTrans (t :: (Type -> Type) -> Type -> Type) where
    -- | Lift a base computation from @m@ into @t m@.
    tLift :: forall m a. (LawfulMonad m) => m a -> t m a

    -- | Lifting preserves 'mPure': @lift (pure x) == pure x@.
    liftReturn ::
        forall m a (x :: a).
        (LawfulMonad m) =>
        MonadEq (t m) a (LiftOp t m a (PureOp m a x)) (PureOp (t m) a x)

    -- | Lifting preserves 'mBind': @lift (mx >>= k) == lift mx >>= (lift . k)@.
    liftBind ::
        forall m a b (k :: a %U -> m b).
        (LawfulMonad m) =>
        foreach (mx :: m a) ->
        MonadEq
            (t m)
            b
            (LiftOp t m b (BindOp m a b mx k))
            (BindOp (t m) a b (LiftOp t m a mx) (LiftComp @t @m @a @b k))

-- | Derived functor map from 'mBind' and 'mPure'.
mMap :: forall m a b. (LawfulMonad m) => (a -> b) -> m a -> m b
mMap f mx = mBind mx (\x -> mPure (f x))

-- | Derived sequencing operator discarding the first result.
mSeq :: forall m a b. (LawfulMonad m) => m a -> m b -> m b
mSeq mx my = mBind mx (\_ -> my)

-- | Derived monadic join.
mJoin :: forall m a. (LawfulMonad m) => m (m a) -> m a
mJoin mmx = mBind mmx (\mx -> mx)

-- | Derived applicative application.
mAp :: forall m a b. (LawfulMonad m) => m (a -> b) -> m a -> m b
mAp mf mx = mBind mf (\f -> mMap f mx)

-- | The identity base monad.
data Identity (a :: Type) = MkIdentity a

-- | Unwrap an 'Identity' computation.
runIdentity :: forall a. Identity a -> a
runIdentity (MkIdentity x) = x

-- | Type-level projection of 'Identity'.
type family UnIdentity (x :: Identity a) :: a where
    UnIdentity (MkIdentity x) = x

type instance MonadEq Identity a x y = x :~: y
type instance PureOp Identity a x = MkIdentity x
type instance BindOp Identity a b mx k = k (UnIdentity mx)

instance LawfulMonad Identity where
    mPure = MkIdentity
    mBind (MkIdentity x) k = k x
    mRefl = Refl
    mSym = sym
    mTrans = trans
    mBindCongL Refl = Refl
    mBindCong mx = case mx of
        MkIdentity x -> \Refl fg -> fg x
    mLeftId = Refl
    mRightId mx = case mx of MkIdentity _ -> Refl
    mAssoc mx = case mx of MkIdentity _ -> Refl

-- | Type-level bind for 'Maybe'.
type family BindMaybe (a :: Type) (b :: Type) (mx :: Maybe a) (k :: a %U -> Maybe b) :: Maybe b where
    BindMaybe _ _ Nothing _ = Nothing
    BindMaybe _ _ (Just x) k = k x

type instance MonadEq Maybe a x y = x :~: y
type instance PureOp Maybe a x = Just x
type instance BindOp Maybe a b mx k = BindMaybe a b mx k

instance LawfulMonad Maybe where
    mPure = Just
    mBind Nothing _ = Nothing
    mBind (Just x) k = k x
    mRefl = Refl
    mSym = sym
    mTrans = trans
    mBindCongL Refl = Refl
    mBindCong mx = case mx of
        Nothing -> \Refl _ -> Refl
        Just x -> \Refl fg -> fg x
    mLeftId = Refl
    mRightId mx = case mx of
        Nothing -> Refl
        Just _ -> Refl
    mAssoc mx = case mx of
        Nothing -> Refl
        Just _ -> Refl

-- | Type-level bind for @Either e@.
type family BindEither (e :: Type) (a :: Type) (b :: Type) (mx :: Either e a) (k :: a %U -> Either e b) :: Either e b where
    BindEither _ _ _ (Left err) _ = Left err
    BindEither _ _ _ (Right x) k = k x

type instance MonadEq (Either e) a x y = x :~: y
type instance PureOp (Either e) a x = Right x
type instance BindOp (Either e) a b mx k = BindEither e a b mx k

instance LawfulMonad (Either e) where
    mPure = Right
    mBind (Left err) _ = Left err
    mBind (Right x) k = k x
    mRefl = Refl
    mSym = sym
    mTrans = trans
    mBindCongL Refl = Refl
    mBindCong mx = case mx of
        Left _ -> \Refl _ -> Refl
        Right x -> \Refl fg -> fg x
    mLeftId = Refl
    mRightId mx = case mx of
        Left _ -> Refl
        Right _ -> Refl
    mAssoc mx = case mx of
        Left _ -> Refl
        Right _ -> Refl
