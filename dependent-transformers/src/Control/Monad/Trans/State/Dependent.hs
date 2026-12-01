{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Verified state monad transformer ('StateT') with FunExt-free pointwise
monad laws, transformer lifting laws, and all four Put-Get algebraic laws
('putPut', 'putGet', 'getPut', 'getGet').
-}
module Control.Monad.Trans.State.Dependent (
    -- * StateT type and equivalence
    StateT (..),
    runStateT,
    evalStateT,
    execStateT,
    UnStateT,
    StateTEq (..),
    RunStateStep,
    StateStep,
    StateLiftCont,

    -- * State operations and type-level bridges
    get,
    put,
    gets,
    modify,
    GetOp,
    PutOp,
    PutSeq,
    PutCont,
    PurePairCont,
    GetGetStep,

    -- * Verified Put-Get algebraic laws
    putPut,
    putGet,
    getPut,
    getGet,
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
    mMap,
 )
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude (fst, snd)

-- | State monad transformer threading mutable state @s@ through monad @m@.
data StateT (s :: Type) (m :: Type -> Type) (a :: Type) = MkStateT (s -> m (a, s))

-- | Run a 'StateT' computation from an initial state, returning @(result, finalState)@.
runStateT :: forall s m a. StateT s m a -> s -> m (a, s)
runStateT (MkStateT f) = f

-- | Run a 'StateT' computation and keep only the result value.
evalStateT :: forall s m a. (LawfulMonad m) => StateT s m a -> s -> m a
evalStateT m s = mMap fst (runStateT m s)

-- | Run a 'StateT' computation and keep only the final state.
execStateT :: forall s m a. (LawfulMonad m) => StateT s m a -> s -> m s
execStateT m s = mMap snd (runStateT m s)

-- | Type-level projection of the state-transition function inside 'StateT'.
type family UnStateT (x :: StateT s m a) :: s %U -> m (a, s) where
    UnStateT (MkStateT f) = f

-- | Type-level pair unpacking step for 'StateT' bind.
type family
    RunStateStep
        (m :: Type -> Type)
        (s :: Type)
        (a :: Type)
        (b :: Type)
        (k :: a %U -> StateT s m b)
        (p :: (a, s)) ::
        m (b, s)
    where
    RunStateStep m s a b k '(aVal, sVal) = UnStateT (k aVal) sVal

-- | Type-level lambda wrapping 'RunStateStep' for 'BindOp'.
type StateStep ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> StateT s m b) -> (a, s) %U -> m (b, s)
type StateStep @s @m @a @b k = \p -> RunStateStep m s a b k p

-- | Type-level lift continuation pairing each result with state @st@.
type StateLiftCont :: forall (s :: Type) (m :: Type -> Type) (a :: Type). s -> a %U -> m (a, s)
type StateLiftCont @s @m @a st = \x -> PureOp m (a, s) '(x, st)

-- | Pointwise setoid equivalence on 'StateT' computations (no FunExt axiom).
data StateTEq (s :: Type) (m :: Type -> Type) (a :: Type) (x :: StateT s m a) (y :: StateT s m a) where
    MkStateTEq ::
        forall {s} {m :: Type -> Type} {a} {x :: StateT s m a} {y :: StateT s m a}.
        (foreach (st :: s) -> MonadEq m (a, s) (UnStateT x st) (UnStateT y st)) ->
        StateTEq s m a x y

type instance MonadEq (StateT s m) a x y = StateTEq s m a x y
type instance PureOp (StateT s m) a x = MkStateT (\st -> PureOp m (a, s) '(x, st))
type instance
    BindOp (StateT s m) a b mx k =
        MkStateT (\st -> BindOp m (a, s) (b, s) (UnStateT mx st) (StateStep @s @m @a @b k))
type instance
    LiftOp (StateT s) m a mx =
        MkStateT (\st -> BindOp m a (a, s) mx (StateLiftCont @s @m @a st))

instance (LawfulMonad m) => LawfulMonad (StateT s m) where
    mPure x = MkStateT (\st -> mPure (x, st))
    mBind (MkStateT f) k = MkStateT (\st -> mBind (f st) (\(x, st') -> runStateT (k x) st'))
    mRefl @a @x = MkStateTEq (\st -> mRefl @m @(a, s) @(UnStateT x st))
    mSym @a @x @y (MkStateTEq eq) =
        MkStateTEq (\st -> mSym @m @(a, s) @(UnStateT x st) @(UnStateT y st) (eq st))
    mTrans @a @x @y @z (MkStateTEq eq1) (MkStateTEq eq2) =
        MkStateTEq
            ( \st ->
                mTrans @m @(a, s) @(UnStateT x st) @(UnStateT y st) @(UnStateT z st) (eq1 st) (eq2 st)
            )
    mBindCongL @a @b @mx @my @k (MkStateTEq eq) =
        MkStateTEq
            (\st -> mBindCongL @m @(a, s) @(b, s) @(UnStateT mx st) @(UnStateT my st) @(StateStep @s @m @a @b k) (eq st))
    mBindCong @a @b @my @f @g mx = case mx of
        MkStateT fn -> \(MkStateTEq eq) fg ->
            MkStateTEq
                ( \st ->
                    mBindCong
                        @m
                        @(a, s)
                        @(b, s)
                        @(UnStateT my st)
                        @(StateStep @s @m @a @b f)
                        @(StateStep @s @m @a @b g)
                        (fn st)
                        (eq st)
                        ( \p -> case p of
                            (x, st') -> case fg x of
                                MkStateTEq eqK -> eqK st'
                        )
                )
    mLeftId @a @b @x @k =
        MkStateTEq (\st -> mLeftId @m @(a, s) @(b, s) @'(x, st) @(StateStep @s @m @a @b k))
    mRightId @a mx = case mx of
        MkStateT fn ->
            MkStateTEq
                ( \st ->
                    mTrans
                        @m
                        @(a, s)
                        @(BindOp m (a, s) (a, s) (fn st) (StateStep @s @m @a @a (PureFun (StateT s m) a)))
                        @(BindOp m (a, s) (a, s) (fn st) (PureFun m (a, s)))
                        @(fn st)
                        ( mBindCong
                            @m
                            @(a, s)
                            @(a, s)
                            @(fn st)
                            @(StateStep @s @m @a @a (PureFun (StateT s m) a))
                            @(PureFun m (a, s))
                            (fn st)
                            (mRefl @m @(a, s) @(fn st))
                            (\p -> case p of (x, st') -> mRefl @m @(a, s) @(PureOp m (a, s) '(x, st')))
                        )
                        (mRightId @m @(a, s) (fn st))
                )
    mAssoc @a @b @c @f @g mx = case mx of
        MkStateT fn ->
            MkStateTEq
                ( \st ->
                    mTrans
                        @m
                        @(c, s)
                        @(BindOp m (b, s) (c, s) (BindOp m (a, s) (b, s) (fn st) (StateStep @s @m @a @b f)) (StateStep @s @m @b @c g))
                        @(BindOp m (a, s) (c, s) (fn st) (BindComp @m @(a, s) @(b, s) @(c, s) (StateStep @s @m @a @b f) (StateStep @s @m @b @c g)))
                        @(BindOp m (a, s) (c, s) (fn st) (StateStep @s @m @a @c (BindComp @(StateT s m) @a @b @c f g)))
                        (mAssoc @m @(a, s) @(b, s) @(c, s) @(StateStep @s @m @a @b f) @(StateStep @s @m @b @c g) (fn st))
                        ( mBindCong
                            @m
                            @(a, s)
                            @(c, s)
                            @(fn st)
                            @(BindComp @m @(a, s) @(b, s) @(c, s) (StateStep @s @m @a @b f) (StateStep @s @m @b @c g))
                            @(StateStep @s @m @a @c (BindComp @(StateT s m) @a @b @c f g))
                            (fn st)
                            (mRefl @m @(a, s) @(fn st))
                            ( \p -> case p of
                                (x, st') ->
                                    mRefl
                                        @m
                                        @(c, s)
                                        @(BindOp m (b, s) (c, s) (UnStateT (f x) st') (StateStep @s @m @b @c g))
                            )
                        )
                )

instance LawfulMonadTrans (StateT s) where
    tLift mx = MkStateT (\st -> mBind mx (\x -> mPure (x, st)))
    liftReturn @m @a @x =
        MkStateTEq (\st -> mLeftId @m @a @(a, s) @x @(StateLiftCont @s @m @a st))
    liftBind @m @a @b @k mx =
        MkStateTEq
            ( \st ->
                mTrans
                    @m
                    @(b, s)
                    @(BindOp m b (b, s) (BindOp m a b mx k) (StateLiftCont @s @m @b st))
                    @(BindOp m a (b, s) mx (BindComp @m @a @b @(b, s) k (StateLiftCont @s @m @b st)))
                    @(BindOp m (a, s) (b, s) (BindOp m a (a, s) mx (StateLiftCont @s @m @a st)) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k)))
                    (mAssoc @m @a @b @(b, s) @k @(StateLiftCont @s @m @b st) mx)
                    ( mSym
                        @m
                        @(b, s)
                        @(BindOp m (a, s) (b, s) (BindOp m a (a, s) mx (StateLiftCont @s @m @a st)) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k)))
                        @(BindOp m a (b, s) mx (BindComp @m @a @b @(b, s) k (StateLiftCont @s @m @b st)))
                        ( mTrans
                            @m
                            @(b, s)
                            @(BindOp m (a, s) (b, s) (BindOp m a (a, s) mx (StateLiftCont @s @m @a st)) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k)))
                            @(BindOp m a (b, s) mx (BindComp @m @a @(a, s) @(b, s) (StateLiftCont @s @m @a st) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k))))
                            @(BindOp m a (b, s) mx (BindComp @m @a @b @(b, s) k (StateLiftCont @s @m @b st)))
                            ( mAssoc
                                @m
                                @a
                                @(a, s)
                                @(b, s)
                                @(StateLiftCont @s @m @a st)
                                @(StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k))
                                mx
                            )
                            ( mBindCong
                                @m
                                @a
                                @(b, s)
                                @mx
                                @(BindComp @m @a @(a, s) @(b, s) (StateLiftCont @s @m @a st) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k)))
                                @(BindComp @m @a @b @(b, s) k (StateLiftCont @s @m @b st))
                                mx
                                (mRefl @m @a @mx)
                                ( \x ->
                                    mLeftId
                                        @m
                                        @(a, s)
                                        @(b, s)
                                        @'(x, st)
                                        @(StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k))
                                )
                            )
                        )
                    )
            )

-- | Read the current state.
get :: forall s m. (LawfulMonad m) => StateT s m s
get = MkStateT (\st -> mPure (st, st))

-- | Overwrite the current state.
put :: forall s m. (LawfulMonad m) => s -> StateT s m ()
put st' = MkStateT (\_ -> mPure ((), st'))

-- | Project a value from the current state.
gets :: forall s m a. (LawfulMonad m) => (s -> a) -> StateT s m a
gets f = MkStateT (\st -> mPure (f st, st))

-- | Update the current state with a pure function.
modify :: forall s m. (LawfulMonad m) => (s -> s) -> StateT s m ()
modify f = MkStateT (\st -> mPure ((), f st))

-- | Type-level bridge for 'get'.
type GetOp :: forall (s :: Type) (m :: Type -> Type). StateT s m s
type GetOp @s @m = MkStateT (\st -> PureOp m (s, s) '(st, st))

-- | Type-level bridge for 'put'.
type PutOp :: forall (s :: Type) (m :: Type -> Type). s -> StateT s m ()
type PutOp @s @m st' = MkStateT (\_ -> PureOp m ((), s) '( '(), st'))

-- | Constant continuation ignoring @()@ for sequencing after 'put'.
type PutSeq :: forall (s :: Type) (m :: Type -> Type) (a :: Type). StateT s m a -> () %U -> StateT s m a
type PutSeq @s @m @a mx = \_ -> mx

-- | Type-level continuation passing the read state directly into 'put'.
type PutCont :: forall (s :: Type) (m :: Type -> Type). s %U -> StateT s m ()
type PutCont @s @m = \st -> PutOp @s @m st

-- | Type-level continuation ignoring @()@ and returning @pure s@.
type PurePairCont :: forall (s :: Type) (m :: Type -> Type). s -> () %U -> StateT s m s
type PurePairCont @s @m st = \_ -> PureOp (StateT s m) s st

-- | Inner continuation @\s2 -> k s1 s2@ for the 'getGet' law.
type GetGetInner ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> StateT s m a) -> s -> s %U -> StateT s m a
type GetGetInner @s @m @a k s1 = \s2 -> k s1 s2

-- | Nested @get >>= (\s2 -> k s1 s2)@ continuation for the 'getGet' law.
type GetGetStep ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> StateT s m a) -> s %U -> StateT s m a
type GetGetStep @s @m @a k = \s1 -> BindOp (StateT s m) s a (GetOp @s @m) (GetGetInner @s @m @a k s1)

-- | Diagonal continuation @\s -> k s s@ for the 'getGet' law.
type DiagCont ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> StateT s m a) -> s %U -> StateT s m a
type DiagCont @s @m @a k = \st -> k st st

-- | State law (Put-Put): @put s1 >> put s2 == put s2@.
putPut ::
    forall s m.
    (LawfulMonad m) =>
    foreach (s1 :: s) ->
    foreach (s2 :: s) ->
    MonadEq
        (StateT s m)
        ()
        (BindOp (StateT s m) () () (PutOp @s @m s1) (PutSeq @s @m @() (PutOp @s @m s2)))
        (PutOp @s @m s2)
putPut s1 s2 =
    MkStateTEq
        ( \_ ->
            mLeftId @m @((), s) @((), s) @'( '(), s1) @(StateStep @s @m @() @() (PutSeq @s @m @() (PutOp @s @m s2)))
        )

-- | State law (Put-Get): @put s >> get == put s >> pure s@.
putGet ::
    forall s m.
    (LawfulMonad m) =>
    foreach (st :: s) ->
    MonadEq
        (StateT s m)
        s
        (BindOp (StateT s m) () s (PutOp @s @m st) (PutSeq @s @m @s (GetOp @s @m)))
        (BindOp (StateT s m) () s (PutOp @s @m st) (PurePairCont @s @m st))
putGet st =
    MkStateTEq
        ( \_ ->
            mTrans
                @m
                @(s, s)
                @(BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (PutSeq @s @m @s (GetOp @s @m))))
                @(PureOp m (s, s) '(st, st))
                @(BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (PurePairCont @s @m st)))
                (mLeftId @m @((), s) @(s, s) @'( '(), st) @(StateStep @s @m @() @s (PutSeq @s @m @s (GetOp @s @m))))
                ( mSym
                    @m
                    @(s, s)
                    @(BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (PurePairCont @s @m st)))
                    @(PureOp m (s, s) '(st, st))
                    (mLeftId @m @((), s) @(s, s) @'( '(), st) @(StateStep @s @m @() @s (PurePairCont @s @m st)))
                )
        )

-- | State law (Get-Put): @get >>= put == pure ()@.
getPut ::
    forall s m.
    (LawfulMonad m) =>
    MonadEq
        (StateT s m)
        ()
        (BindOp (StateT s m) s () (GetOp @s @m) (PutCont @s @m))
        (PureOp (StateT s m) () '())
getPut =
    MkStateTEq
        ( \st ->
            mLeftId @m @(s, s) @((), s) @'(st, st) @(StateStep @s @m @s @() (PutCont @s @m))
        )

-- | State law (Get-Get): @get >>= (\s1 -> get >>= (\s2 -> k s1 s2)) == get >>= (\s -> k s s)@.
getGet ::
    forall s m a (k :: s %U -> s %U -> StateT s m a).
    (LawfulMonad m) =>
    MonadEq
        (StateT s m)
        a
        (BindOp (StateT s m) s a (GetOp @s @m) (GetGetStep @s @m @a k))
        (BindOp (StateT s m) s a (GetOp @s @m) (DiagCont @s @m @a k))
getGet =
    MkStateTEq
        ( \st ->
            mTrans
                @m
                @(a, s)
                @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (GetGetStep @s @m @a k)))
                @(UnStateT (k st st) st)
                @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (DiagCont @s @m @a k)))
                ( mTrans
                    @m
                    @(a, s)
                    @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (GetGetStep @s @m @a k)))
                    @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (GetGetInner @s @m @a k st)))
                    @(UnStateT (k st st) st)
                    (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a (GetGetStep @s @m @a k)))
                    (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a (GetGetInner @s @m @a k st)))
                )
                ( mSym
                    @m
                    @(a, s)
                    @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (DiagCont @s @m @a k)))
                    @(UnStateT (k st st) st)
                    (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a (DiagCont @s @m @a k)))
                )
        )
