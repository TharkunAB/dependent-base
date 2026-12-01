{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Lawful mtl-style state capability class ('LawfulMonadState') with
verified Put-Get algebraic laws ('msPutPut', 'msPutGet', 'msGetPut',
'msGetGet') and lawful lifting instances across 'StateT', 'IdentityT',
'ReaderT', 'ExceptT', and 'WriterT'.
-}
module Control.Monad.State.Class.Dependent (
    -- * Type-level bridges
    StateGetOp,
    StatePutOp,
    StatePutSeq,
    StatePutCont,
    StatePureCont,
    StateGetGetInner,
    StateGetGetStep,
    StateDiagCont,

    -- * Lawful MonadState capability class
    LawfulMonadState (..),
    mGets,
    mModify,
) where

import Control.Monad.Lawful.Dependent (
    BindComp,
    BindOp,
    LawfulMonad (..),
    LiftOp,
    MonadEq,
    PureOp,
    mMap,
 )
import Control.Monad.Trans.Except.Dependent (
    ExceptLiftCont,
    ExceptStep,
    ExceptT (..),
    ExceptTEq (..),
    UnExceptT,
 )
import Control.Monad.Trans.Identity.Dependent (
    IdentityStep,
    IdentityT (..),
    IdentityTEq (..),
    UnIdentityT,
 )
import Control.Monad.Trans.Reader.Dependent (
    ReaderStep,
    ReaderT (..),
    ReaderTEq (..),
    UnReaderT,
 )
import Control.Monad.Trans.State.Dependent (
    GetOp,
    PutOp,
    StateStep,
    StateT (..),
    StateTEq (..),
    UnStateT,
    get,
    put,
 )
import Control.Monad.Trans.Writer.Dependent (
    UnWriterT,
    WriterLiftCont,
    WriterStep,
    WriterT (..),
    WriterTEq (..),
 )
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude (Either (..))

-- | Type-level bridge for 'mGet' in state-capable monad @m@.
type family StateGetOp (s :: Type) (m :: Type -> Type) :: m s

-- | Type-level bridge for 'mPut' in state-capable monad @m@.
type family StatePutOp (s :: Type) (m :: Type -> Type) (st' :: s) :: m ()

-- | Constant continuation ignoring @()@ for sequencing after 'mPut'.
type StatePutSeq :: forall (m :: Type -> Type) (a :: Type). m a -> () %U -> m a
type StatePutSeq @m @a mx = \_ -> mx

-- | Continuation feeding a read state directly into 'mPut'.
type StatePutCont :: forall (s :: Type) (m :: Type -> Type). s %U -> m ()
type StatePutCont @s @m = \st -> StatePutOp s m st

-- | Continuation ignoring @()@ and returning @pure st@.
type StatePureCont :: forall (m :: Type -> Type) (s :: Type). s -> () %U -> m s
type StatePureCont @m @s st = \_ -> PureOp m s st

-- | Inner continuation @\s2 -> k s1 s2@ for 'msGetGet'.
type StateGetGetInner ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> m a) -> s -> s %U -> m a
type StateGetGetInner @s @m @a k s1 = \s2 -> k s1 s2

-- | Nested @get >>= (\s2 -> k s1 s2)@ continuation for 'msGetGet'.
type StateGetGetStep ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> m a) -> s %U -> m a
type StateGetGetStep @s @m @a k = \s1 -> BindOp m s a (StateGetOp s m) (StateGetGetInner @s @m @a k s1)

-- | Diagonal continuation @\st -> k st st@ for 'msGetGet'.
type StateDiagCont ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> m a) -> s %U -> m a
type StateDiagCont @s @m @a k = \st -> k st st

-- | Lawful mtl-style state capability class with verified Put-Get laws.
class (LawfulMonad m) => LawfulMonadState (s :: Type) (m :: Type -> Type) | m -> s where
    -- | Read the current state.
    mGet :: m s

    -- | Overwrite the current state.
    mPut :: s -> m ()

    -- | Associativity specialized to 'StateGetOp'.
    msGetAssoc ::
        forall a b (f :: s %U -> m a) (g :: a %U -> m b).
        MonadEq
            m
            b
            (BindOp m a b (BindOp m s a (StateGetOp s m) f) g)
            (BindOp m s b (StateGetOp s m) (BindComp @m @s @a @b f g))

    -- | Pointwise continuation congruence specialized to 'StateGetOp'.
    msGetCong ::
        forall a (f :: s %U -> m a) (g :: s %U -> m a).
        (foreach (st :: s) -> MonadEq m a (f st) (g st)) ->
        MonadEq m a (BindOp m s a (StateGetOp s m) f) (BindOp m s a (StateGetOp s m) g)

    -- | Associativity specialized to 'StatePutOp'.
    msPutAssoc ::
        forall a b (f :: () %U -> m a) (g :: a %U -> m b).
        foreach (st :: s) ->
        MonadEq
            m
            b
            (BindOp m a b (BindOp m () a (StatePutOp s m st) f) g)
            (BindOp m () b (StatePutOp s m st) (BindComp @m @() @a @b f g))

    -- | Continuation congruence specialized to 'StatePutOp'.
    msPutCong ::
        forall a (f :: () %U -> m a) (g :: () %U -> m a).
        foreach (st :: s) ->
        MonadEq m a (f '()) (g '()) ->
        MonadEq m a (BindOp m () a (StatePutOp s m st) f) (BindOp m () a (StatePutOp s m st) g)

    -- | State law (Put-Put): @put s1 >> put s2 == put s2@.
    msPutPut ::
        foreach (s1 :: s) ->
        foreach (s2 :: s) ->
        MonadEq m () (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (StatePutOp s m s2)

    -- | State law (Put-Get): @put st >> get == put st >> pure st@.
    msPutGet ::
        foreach (st :: s) ->
        MonadEq
            m
            s
            (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m)))
            (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st))

    -- | State law (Get-Put): @get >>= put == pure ()@.
    msGetPut ::
        MonadEq m () (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (PureOp m () '())

    -- | State law (Get-Get): @get >>= (\s1 -> get >>= (\s2 -> k s1 s2)) == get >>= (\s -> k s s)@.
    msGetGet ::
        forall a (k :: s %U -> s %U -> m a).
        MonadEq
            m
            a
            (BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a k))
            (BindOp m s a (StateGetOp s m) (StateDiagCont @s @m @a k))

-- | Project a value from the current state.
mGets :: forall s m a. (LawfulMonadState s m) => (s -> a) -> m a
mGets f = mMap f mGet

-- | Update the current state using a pure function.
mModify :: forall s m. (LawfulMonadState s m) => (s -> s) -> m ()
mModify f = mBind mGet (\st -> mPut (f st))

-- Base instance: StateT s m

type instance StateGetOp s (StateT s m) = GetOp @s @m
type instance StatePutOp s (StateT s m) st' = PutOp @s @m st'

instance (LawfulMonad m) => LawfulMonadState s (StateT s m) where
    mGet = get
    mPut = put
    msGetAssoc @a @b @f @g =
        MkStateTEq
            ( \st ->
                mTrans
                    @m
                    @(b, s)
                    @(BindOp m (a, s) (b, s) (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a f)) (StateStep @s @m @a @b g))
                    @(BindOp m (a, s) (b, s) (UnStateT (f st) st) (StateStep @s @m @a @b g))
                    @(BindOp m (s, s) (b, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @b (BindComp @(StateT s m) @s @a @b f g)))
                    ( mBindCongL
                        @m
                        @(a, s)
                        @(b, s)
                        @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a f))
                        @(UnStateT (f st) st)
                        @(StateStep @s @m @a @b g)
                        (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a f))
                    )
                    ( mSym
                        @m
                        @(b, s)
                        @(BindOp m (s, s) (b, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @b (BindComp @(StateT s m) @s @a @b f g)))
                        @(BindOp m (a, s) (b, s) (UnStateT (f st) st) (StateStep @s @m @a @b g))
                        (mLeftId @m @(s, s) @(b, s) @'(st, st) @(StateStep @s @m @s @b (BindComp @(StateT s m) @s @a @b f g)))
                    )
            )
    msGetCong @a @f @g fg =
        MkStateTEq
            ( \st ->
                mTrans
                    @m
                    @(a, s)
                    @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a f))
                    @(UnStateT (f st) st)
                    @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a g))
                    (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a f))
                    ( mTrans
                        @m
                        @(a, s)
                        @(UnStateT (f st) st)
                        @(UnStateT (g st) st)
                        @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a g))
                        (case fg st of MkStateTEq eqSt -> eqSt st)
                        ( mSym
                            @m
                            @(a, s)
                            @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a g))
                            @(UnStateT (g st) st)
                            (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a g))
                        )
                    )
            )
    msPutAssoc @a @b @f @g st =
        MkStateTEq
            ( \_ ->
                mTrans
                    @m
                    @(b, s)
                    @(BindOp m (a, s) (b, s) (BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a f)) (StateStep @s @m @a @b g))
                    @(BindOp m (a, s) (b, s) (UnStateT (f '()) st) (StateStep @s @m @a @b g))
                    @(BindOp m ((), s) (b, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @b (BindComp @(StateT s m) @() @a @b f g)))
                    ( mBindCongL
                        @m
                        @(a, s)
                        @(b, s)
                        @(BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a f))
                        @(UnStateT (f '()) st)
                        @(StateStep @s @m @a @b g)
                        (mLeftId @m @((), s) @(a, s) @'( '(), st) @(StateStep @s @m @() @a f))
                    )
                    ( mSym
                        @m
                        @(b, s)
                        @(BindOp m ((), s) (b, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @b (BindComp @(StateT s m) @() @a @b f g)))
                        @(BindOp m (a, s) (b, s) (UnStateT (f '()) st) (StateStep @s @m @a @b g))
                        (mLeftId @m @((), s) @(b, s) @'( '(), st) @(StateStep @s @m @() @b (BindComp @(StateT s m) @() @a @b f g)))
                    )
            )
    msPutCong @a @f @g st fg =
        MkStateTEq
            ( \_ ->
                mTrans
                    @m
                    @(a, s)
                    @(BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a f))
                    @(UnStateT (f '()) st)
                    @(BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a g))
                    (mLeftId @m @((), s) @(a, s) @'( '(), st) @(StateStep @s @m @() @a f))
                    ( mTrans
                        @m
                        @(a, s)
                        @(UnStateT (f '()) st)
                        @(UnStateT (g '()) st)
                        @(BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a g))
                        (case fg of MkStateTEq eqSt -> eqSt st)
                        ( mSym
                            @m
                            @(a, s)
                            @(BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a g))
                            @(UnStateT (g '()) st)
                            (mLeftId @m @((), s) @(a, s) @'( '(), st) @(StateStep @s @m @() @a g))
                        )
                    )
            )
    msPutPut s1 s2 =
        MkStateTEq
            ( \_ ->
                mLeftId
                    @m
                    @((), s)
                    @((), s)
                    @'( '(), s1)
                    @(StateStep @s @m @() @() (StatePutSeq @(StateT s m) @() (PutOp @s @m s2)))
            )
    msPutGet st =
        MkStateTEq
            ( \_ ->
                mTrans
                    @m
                    @(s, s)
                    @(BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (StatePutSeq @(StateT s m) @s (GetOp @s @m))))
                    @(PureOp m (s, s) '(st, st))
                    @(BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (StatePureCont @(StateT s m) @s st)))
                    ( mLeftId
                        @m
                        @((), s)
                        @(s, s)
                        @'( '(), st)
                        @(StateStep @s @m @() @s (StatePutSeq @(StateT s m) @s (GetOp @s @m)))
                    )
                    ( mSym
                        @m
                        @(s, s)
                        @(BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (StatePureCont @(StateT s m) @s st)))
                        @(PureOp m (s, s) '(st, st))
                        ( mLeftId
                            @m
                            @((), s)
                            @(s, s)
                            @'( '(), st)
                            @(StateStep @s @m @() @s (StatePureCont @(StateT s m) @s st))
                        )
                    )
            )
    msGetPut =
        MkStateTEq
            ( \st ->
                mLeftId @m @(s, s) @((), s) @'(st, st) @(StateStep @s @m @s @() (StatePutCont @s @(StateT s m)))
            )
    msGetGet @a @k =
        MkStateTEq
            ( \st ->
                mTrans
                    @m
                    @(a, s)
                    @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateGetGetStep @s @(StateT s m) @a k)))
                    @(UnStateT (k st st) st)
                    @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateDiagCont @s @(StateT s m) @a k)))
                    ( mTrans
                        @m
                        @(a, s)
                        @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateGetGetStep @s @(StateT s m) @a k)))
                        @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateGetGetInner @s @(StateT s m) @a k st)))
                        @(UnStateT (k st st) st)
                        (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a (StateGetGetStep @s @(StateT s m) @a k)))
                        (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a (StateGetGetInner @s @(StateT s m) @a k st)))
                    )
                    ( mSym
                        @m
                        @(a, s)
                        @(BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateDiagCont @s @(StateT s m) @a k)))
                        @(UnStateT (k st st) st)
                        (mLeftId @m @(s, s) @(a, s) @'(st, st) @(StateStep @s @m @s @a (StateDiagCont @s @(StateT s m) @a k)))
                    )
            )

-- Lifting instance: IdentityT m

-- | Unwrap a binary continuation inside 'IdentityT'.
type IdGetGetK ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> IdentityT m a) -> s %U -> s %U -> m a
type IdGetGetK @s @m @a k = \s1 s2 -> UnIdentityT (k s1 s2)

type instance StateGetOp s (IdentityT m) = MkIdentityT (StateGetOp s m)
type instance StatePutOp s (IdentityT m) st' = MkIdentityT (StatePutOp s m st')

instance (LawfulMonadState s m) => LawfulMonadState s (IdentityT m) where
    mGet = MkIdentityT mGet
    mPut st = MkIdentityT (mPut st)
    msGetAssoc @a @b @f @g =
        MkIdentityTEq
            ( mTrans
                @m
                @b
                @(BindOp m a b (BindOp m s a (StateGetOp s m) (IdentityStep @m @s @a f)) (IdentityStep @m @a @b g))
                @(BindOp m s b (StateGetOp s m) (BindComp @m @s @a @b (IdentityStep @m @s @a f) (IdentityStep @m @a @b g)))
                @(BindOp m s b (StateGetOp s m) (IdentityStep @m @s @b (BindComp @(IdentityT m) @s @a @b f g)))
                (msGetAssoc @s @m @a @b @(IdentityStep @m @s @a f) @(IdentityStep @m @a @b g))
                ( msGetCong
                    @s
                    @m
                    @b
                    @(BindComp @m @s @a @b (IdentityStep @m @s @a f) (IdentityStep @m @a @b g))
                    @(IdentityStep @m @s @b (BindComp @(IdentityT m) @s @a @b f g))
                    (\st -> mRefl @m @b @(BindOp m a b (UnIdentityT (f st)) (IdentityStep @m @a @b g)))
                )
            )
    msGetCong @a @f @g fg =
        MkIdentityTEq
            ( msGetCong
                @s
                @m
                @a
                @(IdentityStep @m @s @a f)
                @(IdentityStep @m @s @a g)
                (\st -> case fg st of MkIdentityTEq eq -> eq)
            )
    msPutAssoc @a @b @f @g st =
        MkIdentityTEq
            ( mTrans
                @m
                @b
                @(BindOp m a b (BindOp m () a (StatePutOp s m st) (IdentityStep @m @() @a f)) (IdentityStep @m @a @b g))
                @(BindOp m () b (StatePutOp s m st) (BindComp @m @() @a @b (IdentityStep @m @() @a f) (IdentityStep @m @a @b g)))
                @(BindOp m () b (StatePutOp s m st) (IdentityStep @m @() @b (BindComp @(IdentityT m) @() @a @b f g)))
                (msPutAssoc @s @m @a @b @(IdentityStep @m @() @a f) @(IdentityStep @m @a @b g) st)
                ( msPutCong
                    @s
                    @m
                    @b
                    @(BindComp @m @() @a @b (IdentityStep @m @() @a f) (IdentityStep @m @a @b g))
                    @(IdentityStep @m @() @b (BindComp @(IdentityT m) @() @a @b f g))
                    st
                    (mRefl @m @b @(BindOp m a b (UnIdentityT (f '())) (IdentityStep @m @a @b g)))
                )
            )
    msPutCong @a @f @g st (MkIdentityTEq fg) =
        MkIdentityTEq
            (msPutCong @s @m @a @(IdentityStep @m @() @a f) @(IdentityStep @m @() @a g) st fg)
    msPutPut s1 s2 =
        MkIdentityTEq
            ( mTrans
                @m
                @()
                @(BindOp m () () (StatePutOp s m s1) (IdentityStep @m @() @() (StatePutSeq @(IdentityT m) @() (StatePutOp s (IdentityT m) s2))))
                @(BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2)))
                @(StatePutOp s m s2)
                ( msPutCong
                    @s
                    @m
                    @()
                    @(IdentityStep @m @() @() (StatePutSeq @(IdentityT m) @() (StatePutOp s (IdentityT m) s2)))
                    @(StatePutSeq @m @() (StatePutOp s m s2))
                    s1
                    (mRefl @m @() @(StatePutOp s m s2))
                )
                (msPutPut @s @m s1 s2)
            )
    msPutGet st =
        MkIdentityTEq
            ( mTrans
                @m
                @s
                @(BindOp m () s (StatePutOp s m st) (IdentityStep @m @() @s (StatePutSeq @(IdentityT m) @s (StateGetOp s (IdentityT m)))))
                @(BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m)))
                @(BindOp m () s (StatePutOp s m st) (IdentityStep @m @() @s (StatePureCont @(IdentityT m) @s st)))
                ( msPutCong
                    @s
                    @m
                    @s
                    @(IdentityStep @m @() @s (StatePutSeq @(IdentityT m) @s (StateGetOp s (IdentityT m))))
                    @(StatePutSeq @m @s (StateGetOp s m))
                    st
                    (mRefl @m @s @(StateGetOp s m))
                )
                ( mTrans
                    @m
                    @s
                    @(BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m)))
                    @(BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st))
                    @(BindOp m () s (StatePutOp s m st) (IdentityStep @m @() @s (StatePureCont @(IdentityT m) @s st)))
                    (msPutGet @s @m st)
                    ( msPutCong
                        @s
                        @m
                        @s
                        @(StatePureCont @m @s st)
                        @(IdentityStep @m @() @s (StatePureCont @(IdentityT m) @s st))
                        st
                        (mRefl @m @s @(PureOp m s st))
                    )
                )
            )
    msGetPut =
        MkIdentityTEq
            ( mTrans
                @m
                @()
                @(BindOp m s () (StateGetOp s m) (IdentityStep @m @s @() (StatePutCont @s @(IdentityT m))))
                @(BindOp m s () (StateGetOp s m) (StatePutCont @s @m))
                @(PureOp m () '())
                ( msGetCong
                    @s
                    @m
                    @()
                    @(IdentityStep @m @s @() (StatePutCont @s @(IdentityT m)))
                    @(StatePutCont @s @m)
                    (\st -> mRefl @m @() @(StatePutOp s m st))
                )
                (msGetPut @s @m)
            )
    msGetGet @a @k =
        MkIdentityTEq
            ( mTrans
                @m
                @a
                @(BindOp m s a (StateGetOp s m) (IdentityStep @m @s @a (StateGetGetStep @s @(IdentityT m) @a k)))
                @(BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a (IdGetGetK @s @m @a k)))
                @(BindOp m s a (StateGetOp s m) (IdentityStep @m @s @a (StateDiagCont @s @(IdentityT m) @a k)))
                ( msGetCong
                    @s
                    @m
                    @a
                    @(IdentityStep @m @s @a (StateGetGetStep @s @(IdentityT m) @a k))
                    @(StateGetGetStep @s @m @a (IdGetGetK @s @m @a k))
                    ( \s1 ->
                        msGetCong
                            @s
                            @m
                            @a
                            @(IdentityStep @m @s @a (StateGetGetInner @s @(IdentityT m) @a k s1))
                            @(StateGetGetInner @s @m @a (IdGetGetK @s @m @a k) s1)
                            (\s2 -> mRefl @m @a @(UnIdentityT (k s1 s2)))
                    )
                )
                ( mTrans
                    @m
                    @a
                    @(BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a (IdGetGetK @s @m @a k)))
                    @(BindOp m s a (StateGetOp s m) (StateDiagCont @s @m @a (IdGetGetK @s @m @a k)))
                    @(BindOp m s a (StateGetOp s m) (IdentityStep @m @s @a (StateDiagCont @s @(IdentityT m) @a k)))
                    (msGetGet @s @m @a @(IdGetGetK @s @m @a k))
                    ( msGetCong
                        @s
                        @m
                        @a
                        @(StateDiagCont @s @m @a (IdGetGetK @s @m @a k))
                        @(IdentityStep @m @s @a (StateDiagCont @s @(IdentityT m) @a k))
                        (\st -> mRefl @m @a @(UnIdentityT (k st st)))
                    )
                )
            )

-- Lifting instance: ReaderT r m

-- | Unwrap a binary continuation inside 'ReaderT' at environment @env@.
type ReaderGetGetK ::
    forall (r :: Type) (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> ReaderT r m a) -> r -> s %U -> s %U -> m a
type ReaderGetGetK @r @s @m @a k env = \s1 s2 -> UnReaderT (k s1 s2) env

type instance StateGetOp s (ReaderT r m) = MkReaderT (\_ -> StateGetOp s m)
type instance StatePutOp s (ReaderT r m) st' = MkReaderT (\_ -> StatePutOp s m st')

instance (LawfulMonadState s m) => LawfulMonadState s (ReaderT r m) where
    mGet = MkReaderT (\_ -> mGet)
    mPut st = MkReaderT (\_ -> mPut st)
    msGetAssoc @a @b @f @g =
        MkReaderTEq
            ( \env ->
                mTrans
                    @m
                    @b
                    @(BindOp m a b (BindOp m s a (StateGetOp s m) (ReaderStep @r @m @s @a f env)) (ReaderStep @r @m @a @b g env))
                    @(BindOp m s b (StateGetOp s m) (BindComp @m @s @a @b (ReaderStep @r @m @s @a f env) (ReaderStep @r @m @a @b g env)))
                    @(BindOp m s b (StateGetOp s m) (ReaderStep @r @m @s @b (BindComp @(ReaderT r m) @s @a @b f g) env))
                    (msGetAssoc @s @m @a @b @(ReaderStep @r @m @s @a f env) @(ReaderStep @r @m @a @b g env))
                    ( msGetCong
                        @s
                        @m
                        @b
                        @(BindComp @m @s @a @b (ReaderStep @r @m @s @a f env) (ReaderStep @r @m @a @b g env))
                        @(ReaderStep @r @m @s @b (BindComp @(ReaderT r m) @s @a @b f g) env)
                        (\st -> mRefl @m @b @(BindOp m a b (UnReaderT (f st) env) (ReaderStep @r @m @a @b g env)))
                    )
            )
    msGetCong @a @f @g fg =
        MkReaderTEq
            ( \env ->
                msGetCong
                    @s
                    @m
                    @a
                    @(ReaderStep @r @m @s @a f env)
                    @(ReaderStep @r @m @s @a g env)
                    (\st -> case fg st of MkReaderTEq eq -> eq env)
            )
    msPutAssoc @a @b @f @g st =
        MkReaderTEq
            ( \env ->
                mTrans
                    @m
                    @b
                    @(BindOp m a b (BindOp m () a (StatePutOp s m st) (ReaderStep @r @m @() @a f env)) (ReaderStep @r @m @a @b g env))
                    @(BindOp m () b (StatePutOp s m st) (BindComp @m @() @a @b (ReaderStep @r @m @() @a f env) (ReaderStep @r @m @a @b g env)))
                    @(BindOp m () b (StatePutOp s m st) (ReaderStep @r @m @() @b (BindComp @(ReaderT r m) @() @a @b f g) env))
                    (msPutAssoc @s @m @a @b @(ReaderStep @r @m @() @a f env) @(ReaderStep @r @m @a @b g env) st)
                    ( msPutCong
                        @s
                        @m
                        @b
                        @(BindComp @m @() @a @b (ReaderStep @r @m @() @a f env) (ReaderStep @r @m @a @b g env))
                        @(ReaderStep @r @m @() @b (BindComp @(ReaderT r m) @() @a @b f g) env)
                        st
                        (mRefl @m @b @(BindOp m a b (UnReaderT (f '()) env) (ReaderStep @r @m @a @b g env)))
                    )
            )
    msPutCong @a @f @g st (MkReaderTEq fg) =
        MkReaderTEq
            (\env -> msPutCong @s @m @a @(ReaderStep @r @m @() @a f env) @(ReaderStep @r @m @() @a g env) st (fg env))
    msPutPut s1 s2 =
        MkReaderTEq
            ( \env ->
                mTrans
                    @m
                    @()
                    @(BindOp m () () (StatePutOp s m s1) (ReaderStep @r @m @() @() (StatePutSeq @(ReaderT r m) @() (StatePutOp s (ReaderT r m) s2)) env))
                    @(BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2)))
                    @(StatePutOp s m s2)
                    ( msPutCong
                        @s
                        @m
                        @()
                        @(ReaderStep @r @m @() @() (StatePutSeq @(ReaderT r m) @() (StatePutOp s (ReaderT r m) s2)) env)
                        @(StatePutSeq @m @() (StatePutOp s m s2))
                        s1
                        (mRefl @m @() @(StatePutOp s m s2))
                    )
                    (msPutPut @s @m s1 s2)
            )
    msPutGet st =
        MkReaderTEq
            ( \env ->
                mTrans
                    @m
                    @s
                    @(BindOp m () s (StatePutOp s m st) (ReaderStep @r @m @() @s (StatePutSeq @(ReaderT r m) @s (StateGetOp s (ReaderT r m))) env))
                    @(BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m)))
                    @(BindOp m () s (StatePutOp s m st) (ReaderStep @r @m @() @s (StatePureCont @(ReaderT r m) @s st) env))
                    ( msPutCong
                        @s
                        @m
                        @s
                        @(ReaderStep @r @m @() @s (StatePutSeq @(ReaderT r m) @s (StateGetOp s (ReaderT r m))) env)
                        @(StatePutSeq @m @s (StateGetOp s m))
                        st
                        (mRefl @m @s @(StateGetOp s m))
                    )
                    ( mTrans
                        @m
                        @s
                        @(BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m)))
                        @(BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st))
                        @(BindOp m () s (StatePutOp s m st) (ReaderStep @r @m @() @s (StatePureCont @(ReaderT r m) @s st) env))
                        (msPutGet @s @m st)
                        ( msPutCong
                            @s
                            @m
                            @s
                            @(StatePureCont @m @s st)
                            @(ReaderStep @r @m @() @s (StatePureCont @(ReaderT r m) @s st) env)
                            st
                            (mRefl @m @s @(PureOp m s st))
                        )
                    )
            )
    msGetPut =
        MkReaderTEq
            ( \env ->
                mTrans
                    @m
                    @()
                    @(BindOp m s () (StateGetOp s m) (ReaderStep @r @m @s @() (StatePutCont @s @(ReaderT r m)) env))
                    @(BindOp m s () (StateGetOp s m) (StatePutCont @s @m))
                    @(PureOp m () '())
                    ( msGetCong
                        @s
                        @m
                        @()
                        @(ReaderStep @r @m @s @() (StatePutCont @s @(ReaderT r m)) env)
                        @(StatePutCont @s @m)
                        (\st -> mRefl @m @() @(StatePutOp s m st))
                    )
                    (msGetPut @s @m)
            )
    msGetGet @a @k =
        MkReaderTEq
            ( \env ->
                mTrans
                    @m
                    @a
                    @(BindOp m s a (StateGetOp s m) (ReaderStep @r @m @s @a (StateGetGetStep @s @(ReaderT r m) @a k) env))
                    @(BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a (ReaderGetGetK @r @s @m @a k env)))
                    @(BindOp m s a (StateGetOp s m) (ReaderStep @r @m @s @a (StateDiagCont @s @(ReaderT r m) @a k) env))
                    ( msGetCong
                        @s
                        @m
                        @a
                        @(ReaderStep @r @m @s @a (StateGetGetStep @s @(ReaderT r m) @a k) env)
                        @(StateGetGetStep @s @m @a (ReaderGetGetK @r @s @m @a k env))
                        ( \s1 ->
                            msGetCong
                                @s
                                @m
                                @a
                                @(ReaderStep @r @m @s @a (StateGetGetInner @s @(ReaderT r m) @a k s1) env)
                                @(StateGetGetInner @s @m @a (ReaderGetGetK @r @s @m @a k env) s1)
                                (\s2 -> mRefl @m @a @(UnReaderT (k s1 s2) env))
                        )
                    )
                    ( mTrans
                        @m
                        @a
                        @(BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a (ReaderGetGetK @r @s @m @a k env)))
                        @(BindOp m s a (StateGetOp s m) (StateDiagCont @s @m @a (ReaderGetGetK @r @s @m @a k env)))
                        @(BindOp m s a (StateGetOp s m) (ReaderStep @r @m @s @a (StateDiagCont @s @(ReaderT r m) @a k) env))
                        (msGetGet @s @m @a @(ReaderGetGetK @r @s @m @a k env))
                        ( msGetCong
                            @s
                            @m
                            @a
                            @(StateDiagCont @s @m @a (ReaderGetGetK @r @s @m @a k env))
                            @(ReaderStep @r @m @s @a (StateDiagCont @s @(ReaderT r m) @a k) env)
                            (\st -> mRefl @m @a @(UnReaderT (k st st) env))
                        )
                    )
            )

-- Lifting instance: ExceptT e m

type instance StateGetOp s (ExceptT e m) = LiftOp (ExceptT e) m s (StateGetOp s m)
type instance StatePutOp s (ExceptT e m) st' = LiftOp (ExceptT e) m () (StatePutOp s m st')

-- | Helper: unwrap @ExceptT@ continuation for direct binding inside @m@.
type ExceptUnwrapCont ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> ExceptT e m b) -> a %U -> m (Either e b)
type ExceptUnwrapCont @e @m @a @b k = \x -> UnExceptT (k x)

-- | Unwrap a binary continuation inside 'ExceptT'.
type ExceptGetGetK ::
    forall (e :: Type) (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> ExceptT e m a) -> s %U -> s %U -> m (Either e a)
type ExceptGetGetK @e @s @m @a k = \s1 s2 -> UnExceptT (k s1 s2)

-- | Simplify @BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) get ExceptLiftCont) (ExceptStep k)@.
exceptGetCollapse ::
    forall e s m a (k :: s %U -> ExceptT e m a).
    (LawfulMonadState s m) =>
    MonadEq
        m
        (Either e a)
        (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a k))
        (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a k))
exceptGetCollapse =
    mTrans
        @m
        @(Either e a)
        @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a k))
        @(BindOp m s (Either e a) (StateGetOp s m) (BindComp @m @s @(Either e s) @(Either e a) (ExceptLiftCont @e @m @s) (ExceptStep @e @m @s @a k)))
        @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a k))
        (msGetAssoc @s @m @(Either e s) @(Either e a) @(ExceptLiftCont @e @m @s) @(ExceptStep @e @m @s @a k))
        ( msGetCong
            @s
            @m
            @(Either e a)
            @(BindComp @m @s @(Either e s) @(Either e a) (ExceptLiftCont @e @m @s) (ExceptStep @e @m @s @a k))
            @(ExceptUnwrapCont @e @m @s @a k)
            (\st -> mLeftId @m @(Either e s) @(Either e a) @(Right st) @(ExceptStep @e @m @s @a k))
        )

-- | Simplify @BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (put st) ExceptLiftCont) (ExceptStep k)@.
exceptPutCollapse ::
    forall e s m a (k :: () %U -> ExceptT e m a).
    (LawfulMonadState s m) =>
    foreach (st :: s) ->
    MonadEq
        m
        (Either e a)
        (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a k))
        (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a k))
exceptPutCollapse st =
    mTrans
        @m
        @(Either e a)
        @(BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a k))
        @(BindOp m () (Either e a) (StatePutOp s m st) (BindComp @m @() @(Either e ()) @(Either e a) (ExceptLiftCont @e @m @()) (ExceptStep @e @m @() @a k)))
        @(BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a k))
        (msPutAssoc @s @m @(Either e ()) @(Either e a) @(ExceptLiftCont @e @m @()) @(ExceptStep @e @m @() @a k) st)
        ( msPutCong
            @s
            @m
            @(Either e a)
            @(BindComp @m @() @(Either e ()) @(Either e a) (ExceptLiftCont @e @m @()) (ExceptStep @e @m @() @a k))
            @(ExceptUnwrapCont @e @m @() @a k)
            st
            (mLeftId @m @(Either e ()) @(Either e a) @(Right '()) @(ExceptStep @e @m @() @a k))
        )

instance (LawfulMonadState s m) => LawfulMonadState s (ExceptT e m) where
    mGet = MkExceptT (mBind mGet (\st -> mPure (Right st)))
    mPut st = MkExceptT (mBind (mPut st) (\u -> mPure (Right u)))
    msGetAssoc @a @b @f @g =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e b)
                @(BindOp m (Either e a) (Either e b) (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a f)) (ExceptStep @e @m @a @b g))
                @(BindOp m s (Either e b) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g)))
                @(BindOp m (Either e s) (Either e b) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g)))
                ( mTrans
                    @m
                    @(Either e b)
                    @(BindOp m (Either e a) (Either e b) (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a f)) (ExceptStep @e @m @a @b g))
                    @(BindOp m (Either e a) (Either e b) (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f)) (ExceptStep @e @m @a @b g))
                    @(BindOp m s (Either e b) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g)))
                    ( mBindCongL
                        @m
                        @(Either e a)
                        @(Either e b)
                        @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a f))
                        @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f))
                        @(ExceptStep @e @m @a @b g)
                        (exceptGetCollapse @e @s @m @a @f)
                    )
                    ( mTrans
                        @m
                        @(Either e b)
                        @(BindOp m (Either e a) (Either e b) (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f)) (ExceptStep @e @m @a @b g))
                        @(BindOp m s (Either e b) (StateGetOp s m) (BindComp @m @s @(Either e a) @(Either e b) (ExceptUnwrapCont @e @m @s @a f) (ExceptStep @e @m @a @b g)))
                        @(BindOp m s (Either e b) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g)))
                        (msGetAssoc @s @m @(Either e a) @(Either e b) @(ExceptUnwrapCont @e @m @s @a f) @(ExceptStep @e @m @a @b g))
                        ( msGetCong
                            @s
                            @m
                            @(Either e b)
                            @(BindComp @m @s @(Either e a) @(Either e b) (ExceptUnwrapCont @e @m @s @a f) (ExceptStep @e @m @a @b g))
                            @(ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g))
                            (\st -> mRefl @m @(Either e b) @(BindOp m (Either e a) (Either e b) (UnExceptT (f st)) (ExceptStep @e @m @a @b g)))
                        )
                    )
                )
                ( mSym
                    @m
                    @(Either e b)
                    @(BindOp m (Either e s) (Either e b) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g)))
                    @(BindOp m s (Either e b) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g)))
                    (exceptGetCollapse @e @s @m @b @(BindComp @(ExceptT e m) @s @a @b f g))
                )
            )
    msGetCong @a @f @g fg =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e a)
                @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a f))
                @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f))
                @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a g))
                (exceptGetCollapse @e @s @m @a @f)
                ( mTrans
                    @m
                    @(Either e a)
                    @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f))
                    @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a g))
                    @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a g))
                    ( msGetCong
                        @s
                        @m
                        @(Either e a)
                        @(ExceptUnwrapCont @e @m @s @a f)
                        @(ExceptUnwrapCont @e @m @s @a g)
                        (\st -> case fg st of MkExceptTEq eq -> eq)
                    )
                    ( mSym
                        @m
                        @(Either e a)
                        @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a g))
                        @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a g))
                        (exceptGetCollapse @e @s @m @a @g)
                    )
                )
            )
    msPutAssoc @a @b @f @g st =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e b)
                @(BindOp m (Either e a) (Either e b) (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a f)) (ExceptStep @e @m @a @b g))
                @(BindOp m () (Either e b) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g)))
                @(BindOp m (Either e ()) (Either e b) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g)))
                ( mTrans
                    @m
                    @(Either e b)
                    @(BindOp m (Either e a) (Either e b) (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a f)) (ExceptStep @e @m @a @b g))
                    @(BindOp m (Either e a) (Either e b) (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f)) (ExceptStep @e @m @a @b g))
                    @(BindOp m () (Either e b) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g)))
                    ( mBindCongL
                        @m
                        @(Either e a)
                        @(Either e b)
                        @(BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a f))
                        @(BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f))
                        @(ExceptStep @e @m @a @b g)
                        (exceptPutCollapse @e @s @m @a @f st)
                    )
                    ( mTrans
                        @m
                        @(Either e b)
                        @(BindOp m (Either e a) (Either e b) (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f)) (ExceptStep @e @m @a @b g))
                        @(BindOp m () (Either e b) (StatePutOp s m st) (BindComp @m @() @(Either e a) @(Either e b) (ExceptUnwrapCont @e @m @() @a f) (ExceptStep @e @m @a @b g)))
                        @(BindOp m () (Either e b) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g)))
                        (msPutAssoc @s @m @(Either e a) @(Either e b) @(ExceptUnwrapCont @e @m @() @a f) @(ExceptStep @e @m @a @b g) st)
                        ( msPutCong
                            @s
                            @m
                            @(Either e b)
                            @(BindComp @m @() @(Either e a) @(Either e b) (ExceptUnwrapCont @e @m @() @a f) (ExceptStep @e @m @a @b g))
                            @(ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g))
                            st
                            (mRefl @m @(Either e b) @(BindOp m (Either e a) (Either e b) (UnExceptT (f '())) (ExceptStep @e @m @a @b g)))
                        )
                    )
                )
                ( mSym
                    @m
                    @(Either e b)
                    @(BindOp m (Either e ()) (Either e b) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g)))
                    @(BindOp m () (Either e b) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g)))
                    (exceptPutCollapse @e @s @m @b @(BindComp @(ExceptT e m) @() @a @b f g) st)
                )
            )
    msPutCong @a @f @g st (MkExceptTEq fg) =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e a)
                @(BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a f))
                @(BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f))
                @(BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a g))
                (exceptPutCollapse @e @s @m @a @f st)
                ( mTrans
                    @m
                    @(Either e a)
                    @(BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f))
                    @(BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a g))
                    @(BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a g))
                    (msPutCong @s @m @(Either e a) @(ExceptUnwrapCont @e @m @() @a f) @(ExceptUnwrapCont @e @m @() @a g) st fg)
                    ( mSym
                        @m
                        @(Either e a)
                        @(BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a g))
                        @(BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a g))
                        (exceptPutCollapse @e @s @m @a @g st)
                    )
                )
            )
    msPutPut s1 s2 =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e ())
                @(BindOp m (Either e ()) (Either e ()) (BindOp m () (Either e ()) (StatePutOp s m s1) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2))))
                @(BindOp m () (Either e ()) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (ExceptLiftCont @e @m @()))
                @(BindOp m () (Either e ()) (StatePutOp s m s2) (ExceptLiftCont @e @m @()))
                ( mTrans
                    @m
                    @(Either e ())
                    @(BindOp m (Either e ()) (Either e ()) (BindOp m () (Either e ()) (StatePutOp s m s1) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2))))
                    @(BindOp m () (Either e ()) (StatePutOp s m s1) (ExceptUnwrapCont @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2))))
                    @(BindOp m () (Either e ()) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (ExceptLiftCont @e @m @()))
                    (exceptPutCollapse @e @s @m @() @(StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2)) s1)
                    ( mTrans
                        @m
                        @(Either e ())
                        @(BindOp m () (Either e ()) (StatePutOp s m s1) (ExceptUnwrapCont @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2))))
                        @(BindOp m () (Either e ()) (StatePutOp s m s1) (BindComp @m @() @() @(Either e ()) (StatePutSeq @m @() (StatePutOp s m s2)) (ExceptLiftCont @e @m @())))
                        @(BindOp m () (Either e ()) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (ExceptLiftCont @e @m @()))
                        ( msPutCong
                            @s
                            @m
                            @(Either e ())
                            @(ExceptUnwrapCont @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2)))
                            @(BindComp @m @() @() @(Either e ()) (StatePutSeq @m @() (StatePutOp s m s2)) (ExceptLiftCont @e @m @()))
                            s1
                            (mRefl @m @(Either e ()) @(BindOp m () (Either e ()) (StatePutOp s m s2) (ExceptLiftCont @e @m @())))
                        )
                        ( mSym
                            @m
                            @(Either e ())
                            @(BindOp m () (Either e ()) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (ExceptLiftCont @e @m @()))
                            @(BindOp m () (Either e ()) (StatePutOp s m s1) (BindComp @m @() @() @(Either e ()) (StatePutSeq @m @() (StatePutOp s m s2)) (ExceptLiftCont @e @m @())))
                            (msPutAssoc @s @m @() @(Either e ()) @(StatePutSeq @m @() (StatePutOp s m s2)) @(ExceptLiftCont @e @m @()) s1)
                        )
                    )
                )
                ( mBindCongL
                    @m
                    @()
                    @(Either e ())
                    @(BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2)))
                    @(StatePutOp s m s2)
                    @(ExceptLiftCont @e @m @())
                    (msPutPut @s @m s1 s2)
                )
            )
    msPutGet st =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e s)
                @(BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m)))))
                @(BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s))
                @(BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePureCont @(ExceptT e m) @s st)))
                ( mTrans
                    @m
                    @(Either e s)
                    @(BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m)))))
                    @(BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m)))))
                    @(BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s))
                    (exceptPutCollapse @e @s @m @s @(StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m))) st)
                    ( mTrans
                        @m
                        @(Either e s)
                        @(BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m)))))
                        @(BindOp m () (Either e s) (StatePutOp s m st) (BindComp @m @() @s @(Either e s) (StatePutSeq @m @s (StateGetOp s m)) (ExceptLiftCont @e @m @s)))
                        @(BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s))
                        ( msPutCong
                            @s
                            @m
                            @(Either e s)
                            @(ExceptUnwrapCont @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m))))
                            @(BindComp @m @() @s @(Either e s) (StatePutSeq @m @s (StateGetOp s m)) (ExceptLiftCont @e @m @s))
                            st
                            (mRefl @m @(Either e s) @(BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)))
                        )
                        ( mSym
                            @m
                            @(Either e s)
                            @(BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s))
                            @(BindOp m () (Either e s) (StatePutOp s m st) (BindComp @m @() @s @(Either e s) (StatePutSeq @m @s (StateGetOp s m)) (ExceptLiftCont @e @m @s)))
                            (msPutAssoc @s @m @s @(Either e s) @(StatePutSeq @m @s (StateGetOp s m)) @(ExceptLiftCont @e @m @s) st)
                        )
                    )
                )
                ( mTrans
                    @m
                    @(Either e s)
                    @(BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s))
                    @(BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st)))
                    @(BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePureCont @(ExceptT e m) @s st)))
                    ( mTrans
                        @m
                        @(Either e s)
                        @(BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s))
                        @(BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)) (ExceptLiftCont @e @m @s))
                        @(BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st)))
                        ( mBindCongL
                            @m
                            @s
                            @(Either e s)
                            @(BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m)))
                            @(BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st))
                            @(ExceptLiftCont @e @m @s)
                            (msPutGet @s @m st)
                        )
                        ( mTrans
                            @m
                            @(Either e s)
                            @(BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)) (ExceptLiftCont @e @m @s))
                            @(BindOp m () (Either e s) (StatePutOp s m st) (BindComp @m @() @s @(Either e s) (StatePureCont @m @s st) (ExceptLiftCont @e @m @s)))
                            @(BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st)))
                            (msPutAssoc @s @m @s @(Either e s) @(StatePureCont @m @s st) @(ExceptLiftCont @e @m @s) st)
                            ( msPutCong
                                @s
                                @m
                                @(Either e s)
                                @(BindComp @m @() @s @(Either e s) (StatePureCont @m @s st) (ExceptLiftCont @e @m @s))
                                @(ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st))
                                st
                                (mLeftId @m @s @(Either e s) @st @(ExceptLiftCont @e @m @s))
                            )
                        )
                    )
                    ( mSym
                        @m
                        @(Either e s)
                        @(BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePureCont @(ExceptT e m) @s st)))
                        @(BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st)))
                        (exceptPutCollapse @e @s @m @s @(StatePureCont @(ExceptT e m) @s st) st)
                    )
                )
            )
    msGetPut =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e ())
                @(BindOp m (Either e s) (Either e ()) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @() (StatePutCont @s @(ExceptT e m))))
                @(BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @()))
                @(PureOp m (Either e ()) (Right '()))
                ( mTrans
                    @m
                    @(Either e ())
                    @(BindOp m (Either e s) (Either e ()) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @() (StatePutCont @s @(ExceptT e m))))
                    @(BindOp m s (Either e ()) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @() (StatePutCont @s @(ExceptT e m))))
                    @(BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @()))
                    (exceptGetCollapse @e @s @m @() @(StatePutCont @s @(ExceptT e m)))
                    ( mTrans
                        @m
                        @(Either e ())
                        @(BindOp m s (Either e ()) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @() (StatePutCont @s @(ExceptT e m))))
                        @(BindOp m s (Either e ()) (StateGetOp s m) (BindComp @m @s @() @(Either e ()) (StatePutCont @s @m) (ExceptLiftCont @e @m @())))
                        @(BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @()))
                        ( msGetCong
                            @s
                            @m
                            @(Either e ())
                            @(ExceptUnwrapCont @e @m @s @() (StatePutCont @s @(ExceptT e m)))
                            @(BindComp @m @s @() @(Either e ()) (StatePutCont @s @m) (ExceptLiftCont @e @m @()))
                            (\st -> mRefl @m @(Either e ()) @(BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())))
                        )
                        ( mSym
                            @m
                            @(Either e ())
                            @(BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @()))
                            @(BindOp m s (Either e ()) (StateGetOp s m) (BindComp @m @s @() @(Either e ()) (StatePutCont @s @m) (ExceptLiftCont @e @m @())))
                            (msGetAssoc @s @m @() @(Either e ()) @(StatePutCont @s @m) @(ExceptLiftCont @e @m @()))
                        )
                    )
                )
                ( mTrans
                    @m
                    @(Either e ())
                    @(BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @()))
                    @(BindOp m () (Either e ()) (PureOp m () '()) (ExceptLiftCont @e @m @()))
                    @(PureOp m (Either e ()) (Right '()))
                    ( mBindCongL
                        @m
                        @()
                        @(Either e ())
                        @(BindOp m s () (StateGetOp s m) (StatePutCont @s @m))
                        @(PureOp m () '())
                        @(ExceptLiftCont @e @m @())
                        (msGetPut @s @m)
                    )
                    (mLeftId @m @() @(Either e ()) @'() @(ExceptLiftCont @e @m @()))
                )
            )
    msGetGet @a @k =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e a)
                @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateGetGetStep @s @(ExceptT e m) @a k)))
                @(BindOp m s (Either e a) (StateGetOp s m) (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k)))
                @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k)))
                ( mTrans
                    @m
                    @(Either e a)
                    @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateGetGetStep @s @(ExceptT e m) @a k)))
                    @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateGetGetStep @s @(ExceptT e m) @a k)))
                    @(BindOp m s (Either e a) (StateGetOp s m) (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k)))
                    (exceptGetCollapse @e @s @m @a @(StateGetGetStep @s @(ExceptT e m) @a k))
                    ( msGetCong
                        @s
                        @m
                        @(Either e a)
                        @(ExceptUnwrapCont @e @m @s @a (StateGetGetStep @s @(ExceptT e m) @a k))
                        @(StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k))
                        ( \s1 ->
                            mTrans
                                @m
                                @(Either e a)
                                @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateGetGetInner @s @(ExceptT e m) @a k s1)))
                                @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateGetGetInner @s @(ExceptT e m) @a k s1)))
                                @(BindOp m s (Either e a) (StateGetOp s m) (StateGetGetInner @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k) s1))
                                (exceptGetCollapse @e @s @m @a @(StateGetGetInner @s @(ExceptT e m) @a k s1))
                                ( msGetCong
                                    @s
                                    @m
                                    @(Either e a)
                                    @(ExceptUnwrapCont @e @m @s @a (StateGetGetInner @s @(ExceptT e m) @a k s1))
                                    @(StateGetGetInner @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k) s1)
                                    (\s2 -> mRefl @m @(Either e a) @(UnExceptT (k s1 s2)))
                                )
                        )
                    )
                )
                ( mTrans
                    @m
                    @(Either e a)
                    @(BindOp m s (Either e a) (StateGetOp s m) (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k)))
                    @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k)))
                    @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k)))
                    ( mTrans
                        @m
                        @(Either e a)
                        @(BindOp m s (Either e a) (StateGetOp s m) (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k)))
                        @(BindOp m s (Either e a) (StateGetOp s m) (StateDiagCont @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k)))
                        @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k)))
                        (msGetGet @s @m @(Either e a) @(ExceptGetGetK @e @s @m @a k))
                        ( msGetCong
                            @s
                            @m
                            @(Either e a)
                            @(StateDiagCont @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k))
                            @(ExceptUnwrapCont @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k))
                            (\st -> mRefl @m @(Either e a) @(UnExceptT (k st st)))
                        )
                    )
                    ( mSym
                        @m
                        @(Either e a)
                        @(BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k)))
                        @(BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k)))
                        (exceptGetCollapse @e @s @m @a @(StateDiagCont @s @(ExceptT e m) @a k))
                    )
                )
            )

-- Lifting instance: WriterT w m

type instance StateGetOp s (WriterT w m) = LiftOp (WriterT w) m s (StateGetOp s m)
type instance StatePutOp s (WriterT w m) st' = LiftOp (WriterT w) m () (StatePutOp s m st')

-- | Helper: unwrap @WriterT@ continuation at accumulator @acc@ for direct binding inside @m@.
type WriterUnwrapCont ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> WriterT w m b) -> w -> a %U -> m (b, w)
type WriterUnwrapCont @w @m @a @b k acc = \x -> UnWriterT (k x) acc

-- | Unwrap a binary continuation inside 'WriterT' at accumulator @acc@.
type WriterGetGetK ::
    forall (w :: Type) (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> WriterT w m a) -> w -> s %U -> s %U -> m (a, w)
type WriterGetGetK @w @s @m @a k acc = \s1 s2 -> UnWriterT (k s1 s2) acc

-- | Simplify @BindOp m (s, w) (a, w) (BindOp m s (s, w) get (WriterLiftCont acc)) (WriterStep k)@.
writerGetCollapse ::
    forall w s m a (acc :: w) (k :: s %U -> WriterT w m a).
    (LawfulMonadState s m) =>
    MonadEq
        m
        (a, w)
        (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a k))
        (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a k acc))
writerGetCollapse =
    mTrans
        @m
        @(a, w)
        @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a k))
        @(BindOp m s (a, w) (StateGetOp s m) (BindComp @m @s @(s, w) @(a, w) (WriterLiftCont @w @m @s acc) (WriterStep @w @m @s @a k)))
        @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a k acc))
        (msGetAssoc @s @m @(s, w) @(a, w) @(WriterLiftCont @w @m @s acc) @(WriterStep @w @m @s @a k))
        ( msGetCong
            @s
            @m
            @(a, w)
            @(BindComp @m @s @(s, w) @(a, w) (WriterLiftCont @w @m @s acc) (WriterStep @w @m @s @a k))
            @(WriterUnwrapCont @w @m @s @a k acc)
            (\st -> mLeftId @m @(s, w) @(a, w) @'(st, acc) @(WriterStep @w @m @s @a k))
        )

-- | Simplify @BindOp m ((), w) (a, w) (BindOp m () ((), w) (put st) (WriterLiftCont acc)) (WriterStep k)@.
writerPutCollapse ::
    forall w s m a (acc :: w) (k :: () %U -> WriterT w m a).
    (LawfulMonadState s m) =>
    foreach (st :: s) ->
    MonadEq
        m
        (a, w)
        (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a k))
        (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a k acc))
writerPutCollapse st =
    mTrans
        @m
        @(a, w)
        @(BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a k))
        @(BindOp m () (a, w) (StatePutOp s m st) (BindComp @m @() @((), w) @(a, w) (WriterLiftCont @w @m @() acc) (WriterStep @w @m @() @a k)))
        @(BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a k acc))
        (msPutAssoc @s @m @((), w) @(a, w) @(WriterLiftCont @w @m @() acc) @(WriterStep @w @m @() @a k) st)
        ( msPutCong
            @s
            @m
            @(a, w)
            @(BindComp @m @() @((), w) @(a, w) (WriterLiftCont @w @m @() acc) (WriterStep @w @m @() @a k))
            @(WriterUnwrapCont @w @m @() @a k acc)
            st
            (mLeftId @m @((), w) @(a, w) @'( '(), acc) @(WriterStep @w @m @() @a k))
        )

instance (LawfulMonadState s m) => LawfulMonadState s (WriterT w m) where
    mGet = MkWriterT (\acc -> mBind mGet (\st -> mPure (st, acc)))
    mPut st = MkWriterT (\acc -> mBind (mPut st) (\u -> mPure (u, acc)))
    msGetAssoc @a @b @f @g =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @(b, w)
                    @(BindOp m (a, w) (b, w) (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a f)) (WriterStep @w @m @a @b g))
                    @(BindOp m s (b, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc))
                    @(BindOp m (s, w) (b, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g)))
                    ( mTrans
                        @m
                        @(b, w)
                        @(BindOp m (a, w) (b, w) (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a f)) (WriterStep @w @m @a @b g))
                        @(BindOp m (a, w) (b, w) (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc)) (WriterStep @w @m @a @b g))
                        @(BindOp m s (b, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc))
                        ( mBindCongL
                            @m
                            @(a, w)
                            @(b, w)
                            @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a f))
                            @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc))
                            @(WriterStep @w @m @a @b g)
                            (writerGetCollapse @w @s @m @a @acc @f)
                        )
                        ( mTrans
                            @m
                            @(b, w)
                            @(BindOp m (a, w) (b, w) (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc)) (WriterStep @w @m @a @b g))
                            @(BindOp m s (b, w) (StateGetOp s m) (BindComp @m @s @(a, w) @(b, w) (WriterUnwrapCont @w @m @s @a f acc) (WriterStep @w @m @a @b g)))
                            @(BindOp m s (b, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc))
                            (msGetAssoc @s @m @(a, w) @(b, w) @(WriterUnwrapCont @w @m @s @a f acc) @(WriterStep @w @m @a @b g))
                            ( msGetCong
                                @s
                                @m
                                @(b, w)
                                @(BindComp @m @s @(a, w) @(b, w) (WriterUnwrapCont @w @m @s @a f acc) (WriterStep @w @m @a @b g))
                                @(WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc)
                                (\st -> mRefl @m @(b, w) @(BindOp m (a, w) (b, w) (UnWriterT (f st) acc) (WriterStep @w @m @a @b g)))
                            )
                        )
                    )
                    ( mSym
                        @m
                        @(b, w)
                        @(BindOp m (s, w) (b, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g)))
                        @(BindOp m s (b, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc))
                        (writerGetCollapse @w @s @m @b @acc @(BindComp @(WriterT w m) @s @a @b f g))
                    )
            )
    msGetCong @a @f @g fg =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @(a, w)
                    @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a f))
                    @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc))
                    @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a g))
                    (writerGetCollapse @w @s @m @a @acc @f)
                    ( mTrans
                        @m
                        @(a, w)
                        @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc))
                        @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a g acc))
                        @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a g))
                        ( msGetCong
                            @s
                            @m
                            @(a, w)
                            @(WriterUnwrapCont @w @m @s @a f acc)
                            @(WriterUnwrapCont @w @m @s @a g acc)
                            (\st -> case fg st of MkWriterTEq eq -> eq acc)
                        )
                        ( mSym
                            @m
                            @(a, w)
                            @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a g))
                            @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a g acc))
                            (writerGetCollapse @w @s @m @a @acc @g)
                        )
                    )
            )
    msPutAssoc @a @b @f @g st =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @(b, w)
                    @(BindOp m (a, w) (b, w) (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a f)) (WriterStep @w @m @a @b g))
                    @(BindOp m () (b, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc))
                    @(BindOp m ((), w) (b, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g)))
                    ( mTrans
                        @m
                        @(b, w)
                        @(BindOp m (a, w) (b, w) (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a f)) (WriterStep @w @m @a @b g))
                        @(BindOp m (a, w) (b, w) (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc)) (WriterStep @w @m @a @b g))
                        @(BindOp m () (b, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc))
                        ( mBindCongL
                            @m
                            @(a, w)
                            @(b, w)
                            @(BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a f))
                            @(BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc))
                            @(WriterStep @w @m @a @b g)
                            (writerPutCollapse @w @s @m @a @acc @f st)
                        )
                        ( mTrans
                            @m
                            @(b, w)
                            @(BindOp m (a, w) (b, w) (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc)) (WriterStep @w @m @a @b g))
                            @(BindOp m () (b, w) (StatePutOp s m st) (BindComp @m @() @(a, w) @(b, w) (WriterUnwrapCont @w @m @() @a f acc) (WriterStep @w @m @a @b g)))
                            @(BindOp m () (b, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc))
                            (msPutAssoc @s @m @(a, w) @(b, w) @(WriterUnwrapCont @w @m @() @a f acc) @(WriterStep @w @m @a @b g) st)
                            ( msPutCong
                                @s
                                @m
                                @(b, w)
                                @(BindComp @m @() @(a, w) @(b, w) (WriterUnwrapCont @w @m @() @a f acc) (WriterStep @w @m @a @b g))
                                @(WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc)
                                st
                                (mRefl @m @(b, w) @(BindOp m (a, w) (b, w) (UnWriterT (f '()) acc) (WriterStep @w @m @a @b g)))
                            )
                        )
                    )
                    ( mSym
                        @m
                        @(b, w)
                        @(BindOp m ((), w) (b, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g)))
                        @(BindOp m () (b, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc))
                        (writerPutCollapse @w @s @m @b @acc @(BindComp @(WriterT w m) @() @a @b f g) st)
                    )
            )
    msPutCong @a @f @g st (MkWriterTEq fg) =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @(a, w)
                    @(BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a f))
                    @(BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc))
                    @(BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a g))
                    (writerPutCollapse @w @s @m @a @acc @f st)
                    ( mTrans
                        @m
                        @(a, w)
                        @(BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc))
                        @(BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a g acc))
                        @(BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a g))
                        (msPutCong @s @m @(a, w) @(WriterUnwrapCont @w @m @() @a f acc) @(WriterUnwrapCont @w @m @() @a g acc) st (fg acc))
                        ( mSym
                            @m
                            @(a, w)
                            @(BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a g))
                            @(BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a g acc))
                            (writerPutCollapse @w @s @m @a @acc @g st)
                        )
                    )
            )
    msPutPut s1 s2 =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @((), w)
                    @(BindOp m ((), w) ((), w) (BindOp m () ((), w) (StatePutOp s m s1) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2))))
                    @(BindOp m () ((), w) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (WriterLiftCont @w @m @() acc))
                    @(BindOp m () ((), w) (StatePutOp s m s2) (WriterLiftCont @w @m @() acc))
                    ( mTrans
                        @m
                        @((), w)
                        @(BindOp m ((), w) ((), w) (BindOp m () ((), w) (StatePutOp s m s1) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2))))
                        @(BindOp m () ((), w) (StatePutOp s m s1) (WriterUnwrapCont @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)) acc))
                        @(BindOp m () ((), w) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (WriterLiftCont @w @m @() acc))
                        (writerPutCollapse @w @s @m @() @acc @(StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)) s1)
                        ( mTrans
                            @m
                            @((), w)
                            @(BindOp m () ((), w) (StatePutOp s m s1) (WriterUnwrapCont @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)) acc))
                            @(BindOp m () ((), w) (StatePutOp s m s1) (BindComp @m @() @() @((), w) (StatePutSeq @m @() (StatePutOp s m s2)) (WriterLiftCont @w @m @() acc)))
                            @(BindOp m () ((), w) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (WriterLiftCont @w @m @() acc))
                            ( msPutCong
                                @s
                                @m
                                @((), w)
                                @(WriterUnwrapCont @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)) acc)
                                @(BindComp @m @() @() @((), w) (StatePutSeq @m @() (StatePutOp s m s2)) (WriterLiftCont @w @m @() acc))
                                s1
                                (mRefl @m @((), w) @(BindOp m () ((), w) (StatePutOp s m s2) (WriterLiftCont @w @m @() acc)))
                            )
                            ( mSym
                                @m
                                @((), w)
                                @(BindOp m () ((), w) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (WriterLiftCont @w @m @() acc))
                                @(BindOp m () ((), w) (StatePutOp s m s1) (BindComp @m @() @() @((), w) (StatePutSeq @m @() (StatePutOp s m s2)) (WriterLiftCont @w @m @() acc)))
                                (msPutAssoc @s @m @() @((), w) @(StatePutSeq @m @() (StatePutOp s m s2)) @(WriterLiftCont @w @m @() acc) s1)
                            )
                        )
                    )
                    ( mBindCongL
                        @m
                        @()
                        @((), w)
                        @(BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2)))
                        @(StatePutOp s m s2)
                        @(WriterLiftCont @w @m @() acc)
                        (msPutPut @s @m s1 s2)
                    )
            )
    msPutGet st =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @(s, w)
                    @(BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m)))))
                    @(BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc))
                    @(BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePureCont @(WriterT w m) @s st)))
                    ( mTrans
                        @m
                        @(s, w)
                        @(BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m)))))
                        @(BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))) acc))
                        @(BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc))
                        (writerPutCollapse @w @s @m @s @acc @(StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))) st)
                        ( mTrans
                            @m
                            @(s, w)
                            @(BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))) acc))
                            @(BindOp m () (s, w) (StatePutOp s m st) (BindComp @m @() @s @(s, w) (StatePutSeq @m @s (StateGetOp s m)) (WriterLiftCont @w @m @s acc)))
                            @(BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc))
                            ( msPutCong
                                @s
                                @m
                                @(s, w)
                                @(WriterUnwrapCont @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))) acc)
                                @(BindComp @m @() @s @(s, w) (StatePutSeq @m @s (StateGetOp s m)) (WriterLiftCont @w @m @s acc))
                                st
                                (mRefl @m @(s, w) @(BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)))
                            )
                            ( mSym
                                @m
                                @(s, w)
                                @(BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc))
                                @(BindOp m () (s, w) (StatePutOp s m st) (BindComp @m @() @s @(s, w) (StatePutSeq @m @s (StateGetOp s m)) (WriterLiftCont @w @m @s acc)))
                                (msPutAssoc @s @m @s @(s, w) @(StatePutSeq @m @s (StateGetOp s m)) @(WriterLiftCont @w @m @s acc) st)
                            )
                        )
                    )
                    ( mTrans
                        @m
                        @(s, w)
                        @(BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc))
                        @(BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc))
                        @(BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePureCont @(WriterT w m) @s st)))
                        ( mTrans
                            @m
                            @(s, w)
                            @(BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc))
                            @(BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)) (WriterLiftCont @w @m @s acc))
                            @(BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc))
                            ( mBindCongL
                                @m
                                @s
                                @(s, w)
                                @(BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m)))
                                @(BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st))
                                @(WriterLiftCont @w @m @s acc)
                                (msPutGet @s @m st)
                            )
                            ( mTrans
                                @m
                                @(s, w)
                                @(BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)) (WriterLiftCont @w @m @s acc))
                                @(BindOp m () (s, w) (StatePutOp s m st) (BindComp @m @() @s @(s, w) (StatePureCont @m @s st) (WriterLiftCont @w @m @s acc)))
                                @(BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc))
                                (msPutAssoc @s @m @s @(s, w) @(StatePureCont @m @s st) @(WriterLiftCont @w @m @s acc) st)
                                ( msPutCong
                                    @s
                                    @m
                                    @(s, w)
                                    @(BindComp @m @() @s @(s, w) (StatePureCont @m @s st) (WriterLiftCont @w @m @s acc))
                                    @(WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc)
                                    st
                                    (mLeftId @m @s @(s, w) @st @(WriterLiftCont @w @m @s acc))
                                )
                            )
                        )
                        ( mSym
                            @m
                            @(s, w)
                            @(BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePureCont @(WriterT w m) @s st)))
                            @(BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc))
                            (writerPutCollapse @w @s @m @s @acc @(StatePureCont @(WriterT w m) @s st) st)
                        )
                    )
            )
    msGetPut =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @((), w)
                    @(BindOp m (s, w) ((), w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @() (StatePutCont @s @(WriterT w m))))
                    @(BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc))
                    @(PureOp m ((), w) '( '(), acc))
                    ( mTrans
                        @m
                        @((), w)
                        @(BindOp m (s, w) ((), w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @() (StatePutCont @s @(WriterT w m))))
                        @(BindOp m s ((), w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @() (StatePutCont @s @(WriterT w m)) acc))
                        @(BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc))
                        (writerGetCollapse @w @s @m @() @acc @(StatePutCont @s @(WriterT w m)))
                        ( mTrans
                            @m
                            @((), w)
                            @(BindOp m s ((), w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @() (StatePutCont @s @(WriterT w m)) acc))
                            @(BindOp m s ((), w) (StateGetOp s m) (BindComp @m @s @() @((), w) (StatePutCont @s @m) (WriterLiftCont @w @m @() acc)))
                            @(BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc))
                            ( msGetCong
                                @s
                                @m
                                @((), w)
                                @(WriterUnwrapCont @w @m @s @() (StatePutCont @s @(WriterT w m)) acc)
                                @(BindComp @m @s @() @((), w) (StatePutCont @s @m) (WriterLiftCont @w @m @() acc))
                                (\st -> mRefl @m @((), w) @(BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)))
                            )
                            ( mSym
                                @m
                                @((), w)
                                @(BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc))
                                @(BindOp m s ((), w) (StateGetOp s m) (BindComp @m @s @() @((), w) (StatePutCont @s @m) (WriterLiftCont @w @m @() acc)))
                                (msGetAssoc @s @m @() @((), w) @(StatePutCont @s @m) @(WriterLiftCont @w @m @() acc))
                            )
                        )
                    )
                    ( mTrans
                        @m
                        @((), w)
                        @(BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc))
                        @(BindOp m () ((), w) (PureOp m () '()) (WriterLiftCont @w @m @() acc))
                        @(PureOp m ((), w) '( '(), acc))
                        ( mBindCongL
                            @m
                            @()
                            @((), w)
                            @(BindOp m s () (StateGetOp s m) (StatePutCont @s @m))
                            @(PureOp m () '())
                            @(WriterLiftCont @w @m @() acc)
                            (msGetPut @s @m)
                        )
                        (mLeftId @m @() @((), w) @'() @(WriterLiftCont @w @m @() acc))
                    )
            )
    msGetGet @a @k =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @(a, w)
                    @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateGetGetStep @s @(WriterT w m) @a k)))
                    @(BindOp m s (a, w) (StateGetOp s m) (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc)))
                    @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k)))
                    ( mTrans
                        @m
                        @(a, w)
                        @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateGetGetStep @s @(WriterT w m) @a k)))
                        @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateGetGetStep @s @(WriterT w m) @a k) acc))
                        @(BindOp m s (a, w) (StateGetOp s m) (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc)))
                        (writerGetCollapse @w @s @m @a @acc @(StateGetGetStep @s @(WriterT w m) @a k))
                        ( msGetCong
                            @s
                            @m
                            @(a, w)
                            @(WriterUnwrapCont @w @m @s @a (StateGetGetStep @s @(WriterT w m) @a k) acc)
                            @(StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc))
                            ( \s1 ->
                                mTrans
                                    @m
                                    @(a, w)
                                    @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateGetGetInner @s @(WriterT w m) @a k s1)))
                                    @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateGetGetInner @s @(WriterT w m) @a k s1) acc))
                                    @(BindOp m s (a, w) (StateGetOp s m) (StateGetGetInner @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc) s1))
                                    (writerGetCollapse @w @s @m @a @acc @(StateGetGetInner @s @(WriterT w m) @a k s1))
                                    ( msGetCong
                                        @s
                                        @m
                                        @(a, w)
                                        @(WriterUnwrapCont @w @m @s @a (StateGetGetInner @s @(WriterT w m) @a k s1) acc)
                                        @(StateGetGetInner @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc) s1)
                                        (\s2 -> mRefl @m @(a, w) @(UnWriterT (k s1 s2) acc))
                                    )
                            )
                        )
                    )
                    ( mTrans
                        @m
                        @(a, w)
                        @(BindOp m s (a, w) (StateGetOp s m) (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc)))
                        @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k) acc))
                        @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k)))
                        ( mTrans
                            @m
                            @(a, w)
                            @(BindOp m s (a, w) (StateGetOp s m) (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc)))
                            @(BindOp m s (a, w) (StateGetOp s m) (StateDiagCont @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc)))
                            @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k) acc))
                            (msGetGet @s @m @(a, w) @(WriterGetGetK @w @s @m @a k acc))
                            ( msGetCong
                                @s
                                @m
                                @(a, w)
                                @(StateDiagCont @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc))
                                @(WriterUnwrapCont @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k) acc)
                                (\st -> mRefl @m @(a, w) @(UnWriterT (k st st) acc))
                            )
                        )
                        ( mSym
                            @m
                            @(a, w)
                            @(BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k)))
                            @(BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k) acc))
                            (writerGetCollapse @w @s @m @a @acc @(StateDiagCont @s @(WriterT w m) @a k))
                        )
                    )
            )
