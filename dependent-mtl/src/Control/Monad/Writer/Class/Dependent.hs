{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Lawful mtl-style writer capability class ('LawfulMonadWriter') with
verified algebraic laws ('mwTellMempty', 'mwTellAppend', 'mwListenPure',
'mwListenTell', 'mwPassPureId') and lawful lifting instances across
'WriterT', 'IdentityT', 'ReaderT', 'StateT', and 'ExceptT'.
-}
module Control.Monad.Writer.Class.Dependent (
    -- * Type-level bridges
    WriterOp,
    WriterTellOp,
    WriterListenOp,
    WriterPassOp,
    WriterSeqCont,

    -- * Lawful MonadWriter capability class
    LawfulMonadWriter (..),
    mTell,

    -- * Derived verified Writer laws
    mwTellMempty,
    mwTellAppend,
    mwListenPure,
    mwListenTell,
) where

import Control.Monad.Lawful.Dependent (
    BindOp,
    LawfulMonad (..),
    MonadEq,
    PureOp,
 )
import Control.Monad.Trans.Except.Dependent (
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
    StateStep,
    StateT (..),
    StateTEq (..),
    UnStateT,
 )
import Control.Monad.Trans.Writer.Dependent (
    LawfulMonoid (..),
    ListenAccCont,
    ListenOp,
    MappendOp,
    MemptyOp,
    PassAccCont,
    PassOp,
    UnWriterT,
    WriterStep,
    WriterT (..),
    WriterTEq (..),
    listen,
    pass,
    passPureId,
 )
import Data.Function.Dependent (id (..))
import Data.Kind (Type)
import Data.Sigma.Dependent (Sigma (..))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Either (..))

-- | Type-level bridge for 'mWriter' in writer-capable monad @m@.
type family WriterOp (w :: Type) (m :: Type -> Type) (a :: Type) (x :: a) (w1 :: w) :: m a

-- | Type-level bridge for 'mTell' defined as @writer ((), w1)@.
type WriterTellOp :: forall (w :: Type) (m :: Type -> Type). w -> m ()
type WriterTellOp @w @m w1 = WriterOp w m () '() w1

-- | Type-level bridge for 'mListen' in writer-capable monad @m@.
type family WriterListenOp (w :: Type) (m :: Type -> Type) (a :: Type) (mx :: m a) :: m (a, w)

-- | Type-level bridge for 'mPass' in writer-capable monad @m@.
type family
    WriterPassOp (w :: Type) (m :: Type -> Type) (a :: Type) (mx :: m (a, w %U -> w)) ::
        m a

-- | Constant continuation ignoring @()@ for sequencing after 'mTell'.
type WriterSeqCont :: forall (m :: Type -> Type) (a :: Type). m a -> () %U -> m a
type WriterSeqCont @m @a mx = \_ -> mx

-- | Lawful mtl-style writer capability class with verified algebraic laws.
class (LawfulMonoid w, LawfulMonad m) => LawfulMonadWriter (w :: Type) (m :: Type -> Type) | m -> w where
    -- | Emit a result value paired with a log entry.
    mWriter :: forall a. (a, w) -> m a

    -- | Run a computation and expose its local log alongside its result.
    mListen :: forall a. m a -> m (a, w)

    -- | Run a computation producing a log transformation and apply it to its local log.
    mPass :: forall a. m (a, w -> w) -> m a

    -- | Writer identity law: @writer (x, mempty) == pure x@.
    mwWriterMempty ::
        forall a (x :: a).
        MonadEq m a (WriterOp w m a x (MemptyOp w)) (PureOp m a x)

    -- | Binding after 'WriterOp' into a pure result preserves the emitted log.
    mwWriterBindPure ::
        forall a b (x :: a) (y :: b) (w1 :: w) (k :: a %U -> m b).
        (k x :~: PureOp m b y) ->
        MonadEq m b (BindOp m a b (WriterOp w m a x w1) k) (WriterOp w m b y w1)

    -- | Binding after 'WriterOp' into another 'WriterOp' concatenates logs associatively.
    mwWriterBindWriter ::
        forall a b (x :: a) (y :: b) (k :: a %U -> m b).
        foreach (w1 :: w) ->
        foreach (w2 :: w) ->
        (k x :~: WriterOp w m b y w2) ->
        MonadEq m b (BindOp m a b (WriterOp w m a x w1) k) (WriterOp w m b y (MappendOp w w1 w2))

    -- | Listening to a 'WriterOp' exposes its log entry alongside the value.
    mwListenWriter ::
        forall a (x :: a).
        foreach (w1 :: w) ->
        MonadEq m (a, w) (WriterListenOp w m a (WriterOp w m a x w1)) (WriterOp w m (a, w) '(x, w1) w1)

    -- | Listening to a pure computation produces an empty local log.
    mwListenPureCore ::
        forall a (x :: a).
        MonadEq m (a, w) (WriterListenOp w m a (PureOp m a x)) (PureOp m (a, w) '(x, MemptyOp w))

    -- | Congruence of 'mPass' under 'MonadEq'.
    mwPassCong ::
        forall a (mx :: m (a, w %U -> w)) (my :: m (a, w %U -> w)).
        MonadEq m (a, w %U -> w) mx my ->
        MonadEq m a (WriterPassOp w m a mx) (WriterPassOp w m a my)

    -- | Writer law: @pass (pure (x, id)) == pure x@.
    mwPassPureId ::
        forall a (x :: a).
        MonadEq m a (WriterPassOp w m a (PureOp m (a, w %U -> w) '(x, id))) (PureOp m a x)

-- | Append log entry @w1@ onto the ambient writer log.
mTell :: forall w m. (LawfulMonadWriter w m) => w -> m ()
mTell w1 = mWriter ((), w1)

-- | Derived Writer law: @tell mempty == pure ()@.
mwTellMempty ::
    forall w m.
    (LawfulMonadWriter w m) =>
    MonadEq m () (WriterTellOp @w @m (MemptyOp w)) (PureOp m () '())
mwTellMempty = mwWriterMempty @w @m @() @'()

-- | Derived Writer law: @tell w1 >> tell w2 == tell (w1 <> w2)@.
mwTellAppend ::
    forall w m.
    (LawfulMonadWriter w m) =>
    foreach (w1 :: w) ->
    foreach (w2 :: w) ->
    MonadEq
        m
        ()
        (BindOp m () () (WriterTellOp @w @m w1) (WriterSeqCont @m @() (WriterTellOp @w @m w2)))
        (WriterTellOp @w @m (MappendOp w w1 w2))
mwTellAppend w1 w2 =
    mwWriterBindWriter @w @m @() @() @'() @'() @(WriterSeqCont @m @() (WriterTellOp @w @m w2)) w1 w2 Refl

-- | Derived Writer law: @listen (pure x) == pure (x, mempty)@.
mwListenPure ::
    forall w m a (x :: a).
    (LawfulMonadWriter w m) =>
    MonadEq m (a, w) (WriterListenOp w m a (PureOp m a x)) (PureOp m (a, w) '(x, MemptyOp w))
mwListenPure = mwListenPureCore @w @m @a @x

-- | Derived Writer law: @listen (tell w1) == tell w1 >> pure ((), w1)@.
mwListenTell ::
    forall w m.
    (LawfulMonadWriter w m) =>
    foreach (w1 :: w) ->
    MonadEq
        m
        ((), w)
        (WriterListenOp w m () (WriterTellOp @w @m w1))
        (BindOp m () ((), w) (WriterTellOp @w @m w1) (WriterSeqCont @m @((), w) (PureOp m ((), w) '( '(), w1))))
mwListenTell w1 =
    mTrans
        @m
        @((), w)
        @(WriterListenOp w m () (WriterTellOp @w @m w1))
        @(WriterOp w m ((), w) '( '(), w1) w1)
        @(BindOp m () ((), w) (WriterTellOp @w @m w1) (WriterSeqCont @m @((), w) (PureOp m ((), w) '( '(), w1))))
        (mwListenWriter @w @m @() @'() w1)
        ( mSym
            @m
            @((), w)
            @(BindOp m () ((), w) (WriterTellOp @w @m w1) (WriterSeqCont @m @((), w) (PureOp m ((), w) '( '(), w1))))
            @(WriterOp w m ((), w) '( '(), w1) w1)
            (mwWriterBindPure @w @m @() @((), w) @'() @'( '(), w1) @w1 @(WriterSeqCont @m @((), w) (PureOp m ((), w) '( '(), w1))) Refl)
        )

-- Base instance: WriterT w m

-- | Transport the right-hand side of 'MonadEq' along a propositional equality.
eqMonadEqR ::
    forall m a (x :: m a) (y1 :: m a) (y2 :: m a).
    y1 :~: y2 ->
    MonadEq m a x y1 ->
    MonadEq m a x y2
eqMonadEqR Refl eq = eq

-- | Congruence for 'UnWriterT' at accumulator @acc@.
eqUnWriter ::
    forall w m a (acc :: w) (u :: WriterT w m a) (v :: WriterT w m a).
    u :~: v ->
    UnWriterT u acc :~: UnWriterT v acc
eqUnWriter Refl = Refl

-- | Congruence for 'UnIdentityT'.
eqUnIdentity ::
    forall m a (u :: IdentityT m a) (v :: IdentityT m a).
    u :~: v ->
    UnIdentityT u :~: UnIdentityT v
eqUnIdentity Refl = Refl

-- | Congruence for 'UnReaderT' at environment @env@.
eqUnReader ::
    forall r m a (env :: r) (u :: ReaderT r m a) (v :: ReaderT r m a).
    u :~: v ->
    UnReaderT u env :~: UnReaderT v env
eqUnReader Refl = Refl

-- | Congruence for 'UnStateT' at state @st@.
eqUnState ::
    forall s m a (st :: s) (u :: StateT s m a) (v :: StateT s m a).
    u :~: v ->
    UnStateT u st :~: UnStateT v st
eqUnState Refl = Refl

-- | Congruence for 'UnExceptT'.
eqUnExcept ::
    forall e m a (u :: ExceptT e m a) (v :: ExceptT e m a).
    u :~: v ->
    UnExceptT u :~: UnExceptT v
eqUnExcept Refl = Refl

type instance
    WriterOp w (WriterT w m) a x w1 =
        MkWriterT (\acc -> PureOp m (a, w) '(x, MappendOp w acc w1))
type instance WriterListenOp w (WriterT w m) a mx = ListenOp @w @m @a mx
type instance WriterPassOp w (WriterT w m) a mx = PassOp @w @m @a mx

instance (LawfulMonoid w, LawfulMonad m) => LawfulMonadWriter w (WriterT w m) where
    mWriter (x, w1) = MkWriterT (\acc -> mPure (x, wMappend acc w1))
    mListen = listen
    mPass = pass
    mwWriterMempty @a @x =
        MkWriterTEq
            ( \acc -> case wIdR @w acc of
                Refl -> mRefl @m @(a, w) @(PureOp m (a, w) '(x, acc))
            )
    mwWriterBindPure @a @b @x @y @w1 @k eqK =
        MkWriterTEq
            ( \acc ->
                eqMonadEqR
                    @m
                    @(b, w)
                    @(BindOp m (a, w) (b, w) (PureOp m (a, w) '(x, MappendOp w acc w1)) (WriterStep @w @m @a @b k))
                    @(UnWriterT (k x) (MappendOp w acc w1))
                    @(PureOp m (b, w) '(y, MappendOp w acc w1))
                    (eqUnWriter @w @m @b @(MappendOp w acc w1) @(k x) @(PureOp (WriterT w m) b y) eqK)
                    (mLeftId @m @(a, w) @(b, w) @'(x, MappendOp w acc w1) @(WriterStep @w @m @a @b k))
            )
    mwWriterBindWriter @a @b @x @y @k w1 w2 eqK =
        MkWriterTEq
            ( \acc -> case wAssoc @w acc w1 w2 of
                Refl ->
                    eqMonadEqR
                        @m
                        @(b, w)
                        @(BindOp m (a, w) (b, w) (PureOp m (a, w) '(x, MappendOp w acc w1)) (WriterStep @w @m @a @b k))
                        @(UnWriterT (k x) (MappendOp w acc w1))
                        @(PureOp m (b, w) '(y, MappendOp w (MappendOp w acc w1) w2))
                        (eqUnWriter @w @m @b @(MappendOp w acc w1) @(k x) @(WriterOp w (WriterT w m) b y w2) eqK)
                        (mLeftId @m @(a, w) @(b, w) @'(x, MappendOp w acc w1) @(WriterStep @w @m @a @b k))
            )
    mwListenWriter @a @x w1 =
        MkWriterTEq
            ( \acc -> case wIdL @w w1 of
                Refl ->
                    mLeftId @m @(a, w) @((a, w), w) @'(x, w1) @(ListenAccCont @w @m @a acc)
            )
    mwListenPureCore @a @x =
        MkWriterTEq
            ( \acc -> case wIdR @w acc of
                Refl ->
                    mLeftId @m @(a, w) @((a, w), w) @'(x, MemptyOp w) @(ListenAccCont @w @m @a acc)
            )
    mwPassCong @a @mx @my (MkWriterTEq eq) =
        case wMemptyW @w of
            Pair e Refl ->
                MkWriterTEq
                    ( \acc ->
                        mBindCongL
                            @m
                            @((a, w %U -> w), w)
                            @(a, w)
                            @(UnWriterT mx (MemptyOp w))
                            @(UnWriterT my (MemptyOp w))
                            @(PassAccCont @w @m @a acc)
                            (eq e)
                    )
    mwPassPureId @a @x = passPureId @w @m @a @x

-- Lifting instance: IdentityT m

type instance WriterOp w (IdentityT m) a x w1 = MkIdentityT (WriterOp w m a x w1)
type instance WriterListenOp w (IdentityT m) a mx = MkIdentityT (WriterListenOp w m a (UnIdentityT mx))
type instance WriterPassOp w (IdentityT m) a mx = MkIdentityT (WriterPassOp w m a (UnIdentityT mx))

instance (LawfulMonadWriter w m) => LawfulMonadWriter w (IdentityT m) where
    mWriter p = MkIdentityT (mWriter p)
    mListen (MkIdentityT mx) = MkIdentityT (mListen mx)
    mPass (MkIdentityT mx) = MkIdentityT (mPass mx)
    mwWriterMempty @a @x = MkIdentityTEq (mwWriterMempty @w @m @a @x)
    mwWriterBindPure @a @b @x @y @w1 @k eqK =
        MkIdentityTEq
            ( mwWriterBindPure
                @w
                @m
                @a
                @b
                @x
                @y
                @w1
                @(IdentityStep @m @a @b k)
                (eqUnIdentity @m @b @(k x) @(PureOp (IdentityT m) b y) eqK)
            )
    mwWriterBindWriter @a @b @x @y @k w1 w2 eqK =
        MkIdentityTEq
            ( mwWriterBindWriter
                @w
                @m
                @a
                @b
                @x
                @y
                @(IdentityStep @m @a @b k)
                w1
                w2
                (eqUnIdentity @m @b @(k x) @(WriterOp w (IdentityT m) b y w2) eqK)
            )
    mwListenWriter @a @x w1 = MkIdentityTEq (mwListenWriter @w @m @a @x w1)
    mwListenPureCore @a @x = MkIdentityTEq (mwListenPureCore @w @m @a @x)
    mwPassCong @a @mx @my (MkIdentityTEq eq) =
        MkIdentityTEq (mwPassCong @w @m @a @(UnIdentityT mx) @(UnIdentityT my) eq)
    mwPassPureId @a @x = MkIdentityTEq (mwPassPureId @w @m @a @x)

-- Lifting instance: ReaderT r m

type instance WriterOp w (ReaderT r m) a x w1 = MkReaderT (\_ -> WriterOp w m a x w1)
type instance
    WriterListenOp w (ReaderT r m) a mx =
        MkReaderT (\env -> WriterListenOp w m a (UnReaderT mx env))
type instance
    WriterPassOp w (ReaderT r m) a mx =
        MkReaderT (\env -> WriterPassOp w m a (UnReaderT mx env))

instance (LawfulMonadWriter w m) => LawfulMonadWriter w (ReaderT r m) where
    mWriter p = MkReaderT (\_ -> mWriter p)
    mListen (MkReaderT f) = MkReaderT (\env -> mListen (f env))
    mPass (MkReaderT f) = MkReaderT (\env -> mPass (f env))
    mwWriterMempty @a @x = MkReaderTEq (\_ -> mwWriterMempty @w @m @a @x)
    mwWriterBindPure @a @b @x @y @w1 @k eqK =
        MkReaderTEq
            ( \env ->
                mwWriterBindPure
                    @w
                    @m
                    @a
                    @b
                    @x
                    @y
                    @w1
                    @(ReaderStep @r @m @a @b k env)
                    (eqUnReader @r @m @b @env @(k x) @(PureOp (ReaderT r m) b y) eqK)
            )
    mwWriterBindWriter @a @b @x @y @k w1 w2 eqK =
        MkReaderTEq
            ( \env ->
                mwWriterBindWriter
                    @w
                    @m
                    @a
                    @b
                    @x
                    @y
                    @(ReaderStep @r @m @a @b k env)
                    w1
                    w2
                    (eqUnReader @r @m @b @env @(k x) @(WriterOp w (ReaderT r m) b y w2) eqK)
            )
    mwListenWriter @a @x w1 = MkReaderTEq (\_ -> mwListenWriter @w @m @a @x w1)
    mwListenPureCore @a @x = MkReaderTEq (\_ -> mwListenPureCore @w @m @a @x)
    mwPassCong @a @mx @my (MkReaderTEq eq) =
        MkReaderTEq (\env -> mwPassCong @w @m @a @(UnReaderT mx env) @(UnReaderT my env) (eq env))
    mwPassPureId @a @x = MkReaderTEq (\_ -> mwPassPureId @w @m @a @x)

-- Lifting instance: StateT s m

-- | Reassociate @((a, s), w)@ into @((a, w), s)@ for 'mListen' on 'StateT'.
type family StateListenPair (a :: Type) (s :: Type) (w :: Type) (p :: ((a, s), w)) :: ((a, w), s) where
    StateListenPair a s w '( '(x, st), wLog) = '( '(x, wLog), st)

-- | Continuation reassociating 'mListen' results inside 'StateT'.
type StateListenCont ::
    forall (m :: Type -> Type) (a :: Type) (s :: Type) (w :: Type).
    ((a, s), w) %U -> m ((a, w), s)
type StateListenCont @m @a @s @w = \p -> PureOp m ((a, w), s) (StateListenPair a s w p)

-- | Reassociate @((a, w -> w), s)@ into @((a, s), w -> w)@ for 'mPass' on 'StateT'.
type family
    StatePassPair (a :: Type) (s :: Type) (w :: Type) (p :: ((a, w %U -> w), s)) ::
        ((a, s), w %U -> w)
    where
    StatePassPair a s w '( '(x, g), st) = '( '(x, st), g)

-- | Continuation reassociating 'mPass' inputs inside 'StateT'.
type StatePassCont ::
    forall (m :: Type -> Type) (a :: Type) (s :: Type) (w :: Type).
    ((a, w %U -> w), s) %U -> m ((a, s), w %U -> w)
type StatePassCont @m @a @s @w = \p -> PureOp m ((a, s), w %U -> w) (StatePassPair a s w p)

type instance
    WriterOp w (StateT s m) a x w1 =
        MkStateT (\st -> WriterOp w m (a, s) '(x, st) w1)
type instance
    WriterListenOp w (StateT s m) a mx =
        MkStateT (\st -> BindOp m ((a, s), w) ((a, w), s) (WriterListenOp w m (a, s) (UnStateT mx st)) (StateListenCont @m @a @s @w))
type instance
    WriterPassOp w (StateT s m) a mx =
        MkStateT (\st -> WriterPassOp w m (a, s) (BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (UnStateT mx st) (StatePassCont @m @a @s @w)))

instance (LawfulMonadWriter w m) => LawfulMonadWriter w (StateT s m) where
    mWriter (x, w1) = MkStateT (\st -> mWriter ((x, st), w1))
    mListen (MkStateT f) =
        MkStateT (\st -> mBind (mListen (f st)) (\((x, st'), wLog) -> mPure ((x, wLog), st')))
    mPass (MkStateT f) =
        MkStateT (\st -> mPass (mBind (f st) (\((x, g), st') -> mPure ((x, st'), g))))
    mwWriterMempty @a @x =
        MkStateTEq (\st -> mwWriterMempty @w @m @(a, s) @'(x, st))
    mwWriterBindPure @a @b @x @y @w1 @k eqK =
        MkStateTEq
            ( \st ->
                mwWriterBindPure
                    @w
                    @m
                    @(a, s)
                    @(b, s)
                    @'(x, st)
                    @'(y, st)
                    @w1
                    @(StateStep @s @m @a @b k)
                    (eqUnState @s @m @b @st @(k x) @(PureOp (StateT s m) b y) eqK)
            )
    mwWriterBindWriter @a @b @x @y @k w1 w2 eqK =
        MkStateTEq
            ( \st ->
                mwWriterBindWriter
                    @w
                    @m
                    @(a, s)
                    @(b, s)
                    @'(x, st)
                    @'(y, st)
                    @(StateStep @s @m @a @b k)
                    w1
                    w2
                    (eqUnState @s @m @b @st @(k x) @(WriterOp w (StateT s m) b y w2) eqK)
            )
    mwListenWriter @a @x w1 =
        MkStateTEq
            ( \st ->
                mTrans
                    @m
                    @((a, w), s)
                    @(BindOp m ((a, s), w) ((a, w), s) (WriterListenOp w m (a, s) (WriterOp w m (a, s) '(x, st) w1)) (StateListenCont @m @a @s @w))
                    @(BindOp m ((a, s), w) ((a, w), s) (WriterOp w m ((a, s), w) '( '(x, st), w1) w1) (StateListenCont @m @a @s @w))
                    @(WriterOp w m ((a, w), s) '( '(x, w1), st) w1)
                    ( mBindCongL
                        @m
                        @((a, s), w)
                        @((a, w), s)
                        @(WriterListenOp w m (a, s) (WriterOp w m (a, s) '(x, st) w1))
                        @(WriterOp w m ((a, s), w) '( '(x, st), w1) w1)
                        @(StateListenCont @m @a @s @w)
                        (mwListenWriter @w @m @(a, s) @'(x, st) w1)
                    )
                    (mwWriterBindPure @w @m @((a, s), w) @((a, w), s) @'( '(x, st), w1) @'( '(x, w1), st) @w1 @(StateListenCont @m @a @s @w) Refl)
            )
    mwListenPureCore @a @x =
        MkStateTEq
            ( \st ->
                mTrans
                    @m
                    @((a, w), s)
                    @(BindOp m ((a, s), w) ((a, w), s) (WriterListenOp w m (a, s) (PureOp m (a, s) '(x, st))) (StateListenCont @m @a @s @w))
                    @(BindOp m ((a, s), w) ((a, w), s) (PureOp m ((a, s), w) '( '(x, st), MemptyOp w)) (StateListenCont @m @a @s @w))
                    @(PureOp m ((a, w), s) '( '(x, MemptyOp w), st))
                    ( mBindCongL
                        @m
                        @((a, s), w)
                        @((a, w), s)
                        @(WriterListenOp w m (a, s) (PureOp m (a, s) '(x, st)))
                        @(PureOp m ((a, s), w) '( '(x, st), MemptyOp w))
                        @(StateListenCont @m @a @s @w)
                        (mwListenPureCore @w @m @(a, s) @'(x, st))
                    )
                    (mLeftId @m @((a, s), w) @((a, w), s) @'( '(x, st), MemptyOp w) @(StateListenCont @m @a @s @w))
            )
    mwPassCong @a @mx @my (MkStateTEq eq) =
        MkStateTEq
            ( \st ->
                mwPassCong
                    @w
                    @m
                    @(a, s)
                    @(BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (UnStateT mx st) (StatePassCont @m @a @s @w))
                    @(BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (UnStateT my st) (StatePassCont @m @a @s @w))
                    ( mBindCongL
                        @m
                        @((a, w %U -> w), s)
                        @((a, s), w %U -> w)
                        @(UnStateT mx st)
                        @(UnStateT my st)
                        @(StatePassCont @m @a @s @w)
                        (eq st)
                    )
            )
    mwPassPureId @a @x =
        MkStateTEq
            ( \st ->
                mTrans
                    @m
                    @(a, s)
                    @(WriterPassOp w m (a, s) (BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (PureOp m ((a, w %U -> w), s) '( '(x, id), st)) (StatePassCont @m @a @s @w)))
                    @(WriterPassOp w m (a, s) (PureOp m ((a, s), w %U -> w) '( '(x, st), id)))
                    @(PureOp m (a, s) '(x, st))
                    ( mwPassCong
                        @w
                        @m
                        @(a, s)
                        @(BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (PureOp m ((a, w %U -> w), s) '( '(x, id), st)) (StatePassCont @m @a @s @w))
                        @(PureOp m ((a, s), w %U -> w) '( '(x, st), id))
                        (mLeftId @m @((a, w %U -> w), s) @((a, s), w %U -> w) @'( '(x, id), st) @(StatePassCont @m @a @s @w))
                    )
                    (mwPassPureId @w @m @(a, s) @'(x, st))
            )

-- Lifting instance: ExceptT e m

-- | Reassociate @(Either e a, w)@ into @Either e (a, w)@ for 'mListen' on 'ExceptT'.
type family ExceptListenPair (e :: Type) (a :: Type) (w :: Type) (p :: (Either e a, w)) :: Either e (a, w) where
    ExceptListenPair _ _ _ '(Left err, _) = Left err
    ExceptListenPair _ _ _ '(Right x, wLog) = Right '(x, wLog)

-- | Continuation reassociating 'mListen' results inside 'ExceptT'.
type ExceptListenCont ::
    forall (m :: Type -> Type) (e :: Type) (a :: Type) (w :: Type).
    (Either e a, w) %U -> m (Either e (a, w))
type ExceptListenCont @m @e @a @w = \p -> PureOp m (Either e (a, w)) (ExceptListenPair e a w p)

-- | Reassociate @Either e (a, w -> w)@ into @(Either e a, w -> w)@ for 'mPass' on 'ExceptT'.
type family
    ExceptPassPair (e :: Type) (a :: Type) (w :: Type) (res :: Either e (a, w %U -> w)) ::
        (Either e a, w %U -> w)
    where
    ExceptPassPair _ _ _ (Left err) = '(Left err, id)
    ExceptPassPair _ _ _ (Right '(x, g)) = '(Right x, g)

-- | Continuation reassociating 'mPass' inputs inside 'ExceptT'.
type ExceptPassCont ::
    forall (m :: Type -> Type) (e :: Type) (a :: Type) (w :: Type).
    Either e (a, w %U -> w) %U -> m (Either e a, w %U -> w)
type ExceptPassCont @m @e @a @w = \res -> PureOp m (Either e a, w %U -> w) (ExceptPassPair e a w res)

type instance WriterOp w (ExceptT e m) a x w1 = MkExceptT (WriterOp w m (Either e a) (Right x) w1)
type instance
    WriterListenOp w (ExceptT e m) a mx =
        MkExceptT (BindOp m (Either e a, w) (Either e (a, w)) (WriterListenOp w m (Either e a) (UnExceptT mx)) (ExceptListenCont @m @e @a @w))
type instance
    WriterPassOp w (ExceptT e m) a mx =
        MkExceptT (WriterPassOp w m (Either e a) (BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (UnExceptT mx) (ExceptPassCont @m @e @a @w)))

instance (LawfulMonadWriter w m) => LawfulMonadWriter w (ExceptT e m) where
    mWriter (x, w1) = MkExceptT (mWriter (Right x, w1))
    mListen (MkExceptT mx) =
        MkExceptT
            ( mBind
                (mListen mx)
                ( \(res, wLog) -> case res of
                    Left err -> mPure (Left err)
                    Right x -> mPure (Right (x, wLog))
                )
            )
    mPass (MkExceptT mx) =
        MkExceptT
            ( mPass
                ( mBind
                    mx
                    ( \res -> case res of
                        Left err -> mPure (Left err, id)
                        Right (x, g) -> mPure (Right x, g)
                    )
                )
            )
    mwWriterMempty @a @x =
        MkExceptTEq (mwWriterMempty @w @m @(Either e a) @(Right x))
    mwWriterBindPure @a @b @x @y @w1 @k eqK =
        MkExceptTEq
            ( mwWriterBindPure
                @w
                @m
                @(Either e a)
                @(Either e b)
                @(Right x)
                @(Right y)
                @w1
                @(ExceptStep @e @m @a @b k)
                (eqUnExcept @e @m @b @(k x) @(PureOp (ExceptT e m) b y) eqK)
            )
    mwWriterBindWriter @a @b @x @y @k w1 w2 eqK =
        MkExceptTEq
            ( mwWriterBindWriter
                @w
                @m
                @(Either e a)
                @(Either e b)
                @(Right x)
                @(Right y)
                @(ExceptStep @e @m @a @b k)
                w1
                w2
                (eqUnExcept @e @m @b @(k x) @(WriterOp w (ExceptT e m) b y w2) eqK)
            )
    mwListenWriter @a @x w1 =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e (a, w))
                @(BindOp m (Either e a, w) (Either e (a, w)) (WriterListenOp w m (Either e a) (WriterOp w m (Either e a) (Right x) w1)) (ExceptListenCont @m @e @a @w))
                @(BindOp m (Either e a, w) (Either e (a, w)) (WriterOp w m (Either e a, w) '(Right x, w1) w1) (ExceptListenCont @m @e @a @w))
                @(WriterOp w m (Either e (a, w)) (Right '(x, w1)) w1)
                ( mBindCongL
                    @m
                    @(Either e a, w)
                    @(Either e (a, w))
                    @(WriterListenOp w m (Either e a) (WriterOp w m (Either e a) (Right x) w1))
                    @(WriterOp w m (Either e a, w) '(Right x, w1) w1)
                    @(ExceptListenCont @m @e @a @w)
                    (mwListenWriter @w @m @(Either e a) @(Right x) w1)
                )
                (mwWriterBindPure @w @m @(Either e a, w) @(Either e (a, w)) @'(Right x, w1) @(Right '(x, w1)) @w1 @(ExceptListenCont @m @e @a @w) Refl)
            )
    mwListenPureCore @a @x =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e (a, w))
                @(BindOp m (Either e a, w) (Either e (a, w)) (WriterListenOp w m (Either e a) (PureOp m (Either e a) (Right x))) (ExceptListenCont @m @e @a @w))
                @(BindOp m (Either e a, w) (Either e (a, w)) (PureOp m (Either e a, w) '(Right x, MemptyOp w)) (ExceptListenCont @m @e @a @w))
                @(PureOp m (Either e (a, w)) (Right '(x, MemptyOp w)))
                ( mBindCongL
                    @m
                    @(Either e a, w)
                    @(Either e (a, w))
                    @(WriterListenOp w m (Either e a) (PureOp m (Either e a) (Right x)))
                    @(PureOp m (Either e a, w) '(Right x, MemptyOp w))
                    @(ExceptListenCont @m @e @a @w)
                    (mwListenPureCore @w @m @(Either e a) @(Right x))
                )
                (mLeftId @m @(Either e a, w) @(Either e (a, w)) @'(Right x, MemptyOp w) @(ExceptListenCont @m @e @a @w))
            )
    mwPassCong @a @mx @my (MkExceptTEq eq) =
        MkExceptTEq
            ( mwPassCong
                @w
                @m
                @(Either e a)
                @(BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (UnExceptT mx) (ExceptPassCont @m @e @a @w))
                @(BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (UnExceptT my) (ExceptPassCont @m @e @a @w))
                ( mBindCongL
                    @m
                    @(Either e (a, w %U -> w))
                    @(Either e a, w %U -> w)
                    @(UnExceptT mx)
                    @(UnExceptT my)
                    @(ExceptPassCont @m @e @a @w)
                    eq
                )
            )
    mwPassPureId @a @x =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e a)
                @(WriterPassOp w m (Either e a) (BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (PureOp m (Either e (a, w %U -> w)) (Right '(x, id))) (ExceptPassCont @m @e @a @w)))
                @(WriterPassOp w m (Either e a) (PureOp m (Either e a, w %U -> w) '(Right x, id)))
                @(PureOp m (Either e a) (Right x))
                ( mwPassCong
                    @w
                    @m
                    @(Either e a)
                    @(BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (PureOp m (Either e (a, w %U -> w)) (Right '(x, id))) (ExceptPassCont @m @e @a @w))
                    @(PureOp m (Either e a, w %U -> w) '(Right x, id))
                    (mLeftId @m @(Either e (a, w %U -> w)) @(Either e a, w %U -> w) @(Right '(x, id)) @(ExceptPassCont @m @e @a @w))
                )
                (mwPassPureId @w @m @(Either e a) @(Right x))
            )
