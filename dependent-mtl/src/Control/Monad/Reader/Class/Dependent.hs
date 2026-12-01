{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Lawful mtl-style reader capability class ('LawfulMonadReader') with
verified algebraic laws ('mrLocalId', 'mrLocalComp', 'mrAskLocal',
'mrAskBindDrop') and lawful lifting instances across 'ReaderT', 'IdentityT',
'StateT', 'ExceptT', and 'WriterT'.
-}
module Control.Monad.Reader.Class.Dependent (
    -- * Type-level bridges
    ReaderAsksOp,
    ReaderAskOp,
    ReaderLocalOp,
    ReaderMapCont,
    ReaderConstCont,

    -- * Lawful MonadReader capability class
    LawfulMonadReader (..),
    mAsk,

    -- * Derived verified Reader laws
    mrAskLocal,
    mrAskBindDrop,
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
    LocalOp,
    ReaderStep,
    ReaderT (..),
    ReaderTEq (..),
    UnReaderT,
    asks,
    local,
    localComp,
    localId,
 )
import Control.Monad.Trans.State.Dependent (
    StateStep,
    StateT (..),
    StateTEq (..),
    UnStateT,
 )
import Control.Monad.Trans.Writer.Dependent (
    UnWriterT,
    WriterStep,
    WriterT (..),
    WriterTEq (..),
 )
import Data.Category.Dependent (CompFun)
import Data.Function.Dependent (id (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Either (..))

-- | Type-level bridge for 'mAsks' in reader-capable monad @m@.
type family ReaderAsksOp (r :: Type) (m :: Type -> Type) (a :: Type) (g :: r %U -> a) :: m a

-- | Type-level bridge for 'mAsk' defined as @asks id@.
type ReaderAskOp :: forall (r :: Type) (m :: Type -> Type). m r
type ReaderAskOp @r @m = ReaderAsksOp r m r id

-- | Type-level bridge for 'mLocal' in reader-capable monad @m@.
type family
    ReaderLocalOp (r :: Type) (m :: Type -> Type) (a :: Type) (f :: r %U -> r) (mx :: m a) ::
        m a

-- | Type-level map continuation @\x -> PureOp m r (f x)@.
type ReaderMapCont :: forall (r :: Type) (m :: Type -> Type). (r %U -> r) -> r %U -> m r
type ReaderMapCont @r @m f = \x -> PureOp m r (f x)

-- | Constant continuation ignoring the environment value.
type ReaderConstCont :: forall (r :: Type) (m :: Type -> Type) (a :: Type). m a -> r %U -> m a
type ReaderConstCont @r @m @a mx = \_ -> mx

-- | Lawful mtl-style reader capability class with verified laws.
class (LawfulMonad m) => LawfulMonadReader (r :: Type) (m :: Type -> Type) | m -> r where
    -- | Project a value from the ambient read-only environment.
    mAsks :: forall a. (r -> a) -> m a

    -- | Run a computation under a locally transformed environment.
    mLocal :: forall a. (r -> r) -> m a -> m a

    -- | Reader law: @local id mx == mx@.
    mrLocalId :: forall a (mx :: m a). MonadEq m a (ReaderLocalOp r m a id mx) mx

    -- | Reader law: @local f (local g mx) == local (g . f) mx@.
    mrLocalComp ::
        forall a (f :: r %U -> r) (g :: r %U -> r) (mx :: m a).
        MonadEq
            m
            a
            (ReaderLocalOp r m a f (ReaderLocalOp r m a g mx))
            (ReaderLocalOp r m a (CompFun g f) mx)

    -- | Pointwise congruence of 'ReaderAsksOp'.
    mrAsksCong ::
        forall a (f :: r %U -> a) (g :: r %U -> a).
        (foreach (env :: r) -> f env :~: g env) ->
        MonadEq m a (ReaderAsksOp r m a f) (ReaderAsksOp r m a g)

    -- | Reader law: @local f (asks g) == asks (g . f)@.
    mrLocalAsks ::
        forall a (f :: r %U -> r) (g :: r %U -> a).
        MonadEq m a (ReaderLocalOp r m a f (ReaderAsksOp r m a g)) (ReaderAsksOp r m a (CompFun g f))

    -- | Reduction law: if @k (g env) == pure (h env)@ for every @env@, then @asks g >>= k == asks h@.
    mrAsksBindPure ::
        forall a b (g :: r %U -> a) (k :: a %U -> m b) (h :: r %U -> b).
        (foreach (env :: r) -> MonadEq m b (k (g env)) (PureOp m b (h env))) ->
        MonadEq m b (BindOp m a b (ReaderAsksOp r m a g) k) (ReaderAsksOp r m b h)

    -- | Elimination law: if @k (g env) == my@ for every @env@, then @asks g >>= k == my@.
    mrAsksBindConst ::
        forall a b (g :: r %U -> a) (k :: a %U -> m b) (my :: m b).
        (foreach (env :: r) -> MonadEq m b (k (g env)) my) ->
        MonadEq m b (BindOp m a b (ReaderAsksOp r m a g) k) my

-- | Read the full ambient environment.
mAsk :: forall r m. (LawfulMonadReader r m) => m r
mAsk = mAsks id

-- | Derived Reader law: @local f ask == ask >>= (pure . f)@.
mrAskLocal ::
    forall r m (f :: r %U -> r).
    (LawfulMonadReader r m) =>
    MonadEq
        m
        r
        (ReaderLocalOp r m r f (ReaderAskOp @r @m))
        (BindOp m r r (ReaderAskOp @r @m) (ReaderMapCont @r @m f))
mrAskLocal =
    mTrans
        @m
        @r
        @(ReaderLocalOp r m r f (ReaderAsksOp r m r id))
        @(ReaderAsksOp r m r (CompFun id f))
        @(BindOp m r r (ReaderAsksOp r m r id) (ReaderMapCont @r @m f))
        (mrLocalAsks @r @m @r @f @id)
        ( mSym
            @m
            @r
            @(BindOp m r r (ReaderAsksOp r m r id) (ReaderMapCont @r @m f))
            @(ReaderAsksOp r m r (CompFun id f))
            ( mrAsksBindPure
                @r
                @m
                @r
                @r
                @id
                @(ReaderMapCont @r @m f)
                @(CompFun id f)
                (\env -> mRefl @m @r @(PureOp m r (f env)))
            )
        )

-- | Derived Reader law: @ask >>= (\_ -> mx) == mx@.
mrAskBindDrop ::
    forall r m a (mx :: m a).
    (LawfulMonadReader r m) =>
    MonadEq m a (BindOp m r a (ReaderAskOp @r @m) (ReaderConstCont @r @m @a mx)) mx
mrAskBindDrop =
    mrAsksBindConst
        @r
        @m
        @r
        @a
        @id
        @(ReaderConstCont @r @m @a mx)
        @mx
        (\_ -> mRefl @m @a @mx)

-- Base instance: ReaderT r m

-- | Lift propositional equality on values to 'MonadEq' on 'PureOp'.
eqPure ::
    forall m a (x :: a) (y :: a).
    (LawfulMonad m) =>
    x :~: y ->
    MonadEq m a (PureOp m a x) (PureOp m a y)
eqPure Refl = mRefl @m @a @(PureOp m a x)

type instance ReaderAsksOp r (ReaderT r m) a g = MkReaderT (\env -> PureOp m a (g env))
type instance ReaderLocalOp r (ReaderT r m) a f mx = LocalOp @r @m @a f mx

instance (LawfulMonad m) => LawfulMonadReader r (ReaderT r m) where
    mAsks = asks
    mLocal = local
    mrLocalId @a @mx = localId @r @m @a @mx
    mrLocalComp @a @f @g @mx = localComp @r @m @a @f @g @mx
    mrAsksCong @a @f @g eq =
        MkReaderTEq (\env -> eqPure @m @a @(f env) @(g env) (eq env))
    mrLocalAsks @a @f @g = MkReaderTEq (\env -> mRefl @m @a @(PureOp m a (g (f env))))
    mrAsksBindPure @a @b @g @k @h eq =
        MkReaderTEq
            ( \env ->
                mTrans
                    @m
                    @b
                    @(BindOp m a b (PureOp m a (g env)) (ReaderStep @r @m @a @b k env))
                    @(UnReaderT (k (g env)) env)
                    @(PureOp m b (h env))
                    (mLeftId @m @a @b @(g env) @(ReaderStep @r @m @a @b k env))
                    (case eq env of MkReaderTEq eqEnv -> eqEnv env)
            )
    mrAsksBindConst @a @b @g @k @my eq =
        MkReaderTEq
            ( \env ->
                mTrans
                    @m
                    @b
                    @(BindOp m a b (PureOp m a (g env)) (ReaderStep @r @m @a @b k env))
                    @(UnReaderT (k (g env)) env)
                    @(UnReaderT my env)
                    (mLeftId @m @a @b @(g env) @(ReaderStep @r @m @a @b k env))
                    (case eq env of MkReaderTEq eqEnv -> eqEnv env)
            )

-- Lifting instance: IdentityT m

type instance ReaderAsksOp r (IdentityT m) a g = MkIdentityT (ReaderAsksOp r m a g)
type instance ReaderLocalOp r (IdentityT m) a f mx = MkIdentityT (ReaderLocalOp r m a f (UnIdentityT mx))

instance (LawfulMonadReader r m) => LawfulMonadReader r (IdentityT m) where
    mAsks g = MkIdentityT (mAsks g)
    mLocal f (MkIdentityT mx) = MkIdentityT (mLocal f mx)
    mrLocalId @a @mx = MkIdentityTEq (mrLocalId @r @m @a @(UnIdentityT mx))
    mrLocalComp @a @f @g @mx = MkIdentityTEq (mrLocalComp @r @m @a @f @g @(UnIdentityT mx))
    mrAsksCong @a @f @g eq = MkIdentityTEq (mrAsksCong @r @m @a @f @g eq)
    mrLocalAsks @a @f @g = MkIdentityTEq (mrLocalAsks @r @m @a @f @g)
    mrAsksBindPure @a @b @g @k @h eq =
        MkIdentityTEq
            ( mrAsksBindPure
                @r
                @m
                @a
                @b
                @g
                @(IdentityStep @m @a @b k)
                @h
                (\env -> case eq env of MkIdentityTEq e -> e)
            )
    mrAsksBindConst @a @b @g @k @my eq =
        MkIdentityTEq
            ( mrAsksBindConst
                @r
                @m
                @a
                @b
                @g
                @(IdentityStep @m @a @b k)
                @(UnIdentityT my)
                (\env -> case eq env of MkIdentityTEq e -> e)
            )

-- Lifting instance: StateT s m

-- | Pair a reader projection with a fixed state value.
type StateAsksFn :: forall (r :: Type) (a :: Type) (s :: Type). (r %U -> a) -> s -> r %U -> (a, s)
type StateAsksFn @r @a @s g st = \env -> '(g env, st)

type instance
    ReaderAsksOp r (StateT s m) a g =
        MkStateT (\st -> ReaderAsksOp r m (a, s) (StateAsksFn @r @a @s g st))
type instance
    ReaderLocalOp r (StateT s m) a f mx =
        MkStateT (\st -> ReaderLocalOp r m (a, s) f (UnStateT mx st))

instance (LawfulMonadReader r m) => LawfulMonadReader r (StateT s m) where
    mAsks g = MkStateT (\st -> mAsks (\env -> (g env, st)))
    mLocal f (MkStateT run) = MkStateT (\st -> mLocal f (run st))
    mrLocalId @a @mx = MkStateTEq (\st -> mrLocalId @r @m @(a, s) @(UnStateT mx st))
    mrLocalComp @a @f @g @mx = MkStateTEq (\st -> mrLocalComp @r @m @(a, s) @f @g @(UnStateT mx st))
    mrAsksCong @a @f @g eq =
        MkStateTEq
            ( \st ->
                mrAsksCong
                    @r
                    @m
                    @(a, s)
                    @(StateAsksFn @r @a @s f st)
                    @(StateAsksFn @r @a @s g st)
                    (\env -> case eq env of Refl -> Refl)
            )
    mrLocalAsks @a @f @g =
        MkStateTEq
            ( \st ->
                mTrans
                    @m
                    @(a, s)
                    @(ReaderLocalOp r m (a, s) f (ReaderAsksOp r m (a, s) (StateAsksFn @r @a @s g st)))
                    @(ReaderAsksOp r m (a, s) (CompFun (StateAsksFn @r @a @s g st) f))
                    @(ReaderAsksOp r m (a, s) (StateAsksFn @r @a @s (CompFun g f) st))
                    (mrLocalAsks @r @m @(a, s) @f @(StateAsksFn @r @a @s g st))
                    ( mrAsksCong
                        @r
                        @m
                        @(a, s)
                        @(CompFun (StateAsksFn @r @a @s g st) f)
                        @(StateAsksFn @r @a @s (CompFun g f) st)
                        (\_ -> Refl)
                    )
            )
    mrAsksBindPure @a @b @g @k @h eq =
        MkStateTEq
            ( \st ->
                mrAsksBindPure
                    @r
                    @m
                    @(a, s)
                    @(b, s)
                    @(StateAsksFn @r @a @s g st)
                    @(StateStep @s @m @a @b k)
                    @(StateAsksFn @r @b @s h st)
                    (\env -> case eq env of MkStateTEq eqSt -> eqSt st)
            )
    mrAsksBindConst @a @b @g @k @my eq =
        MkStateTEq
            ( \st ->
                mrAsksBindConst
                    @r
                    @m
                    @(a, s)
                    @(b, s)
                    @(StateAsksFn @r @a @s g st)
                    @(StateStep @s @m @a @b k)
                    @(UnStateT my st)
                    (\env -> case eq env of MkStateTEq eqSt -> eqSt st)
            )

-- Lifting instance: ExceptT e m

-- | Wrap a reader projection in 'Right'.
type ExceptAsksFn :: forall (e :: Type) (r :: Type) (a :: Type). (r %U -> a) -> r %U -> Either e a
type ExceptAsksFn @e @r @a g = \env -> Right (g env)

type instance
    ReaderAsksOp r (ExceptT e m) a g =
        MkExceptT (ReaderAsksOp r m (Either e a) (ExceptAsksFn @e @r @a g))
type instance
    ReaderLocalOp r (ExceptT e m) a f mx =
        MkExceptT (ReaderLocalOp r m (Either e a) f (UnExceptT mx))

instance (LawfulMonadReader r m) => LawfulMonadReader r (ExceptT e m) where
    mAsks g = MkExceptT (mAsks (\env -> Right (g env)))
    mLocal f (MkExceptT mx) = MkExceptT (mLocal f mx)
    mrLocalId @a @mx = MkExceptTEq (mrLocalId @r @m @(Either e a) @(UnExceptT mx))
    mrLocalComp @a @f @g @mx = MkExceptTEq (mrLocalComp @r @m @(Either e a) @f @g @(UnExceptT mx))
    mrAsksCong @a @f @g eq =
        MkExceptTEq
            ( mrAsksCong
                @r
                @m
                @(Either e a)
                @(ExceptAsksFn @e @r @a f)
                @(ExceptAsksFn @e @r @a g)
                (\env -> case eq env of Refl -> Refl)
            )
    mrLocalAsks @a @f @g =
        MkExceptTEq
            ( mTrans
                @m
                @(Either e a)
                @(ReaderLocalOp r m (Either e a) f (ReaderAsksOp r m (Either e a) (ExceptAsksFn @e @r @a g)))
                @(ReaderAsksOp r m (Either e a) (CompFun (ExceptAsksFn @e @r @a g) f))
                @(ReaderAsksOp r m (Either e a) (ExceptAsksFn @e @r @a (CompFun g f)))
                (mrLocalAsks @r @m @(Either e a) @f @(ExceptAsksFn @e @r @a g))
                ( mrAsksCong
                    @r
                    @m
                    @(Either e a)
                    @(CompFun (ExceptAsksFn @e @r @a g) f)
                    @(ExceptAsksFn @e @r @a (CompFun g f))
                    (\_ -> Refl)
                )
            )
    mrAsksBindPure @a @b @g @k @h eq =
        MkExceptTEq
            ( mrAsksBindPure
                @r
                @m
                @(Either e a)
                @(Either e b)
                @(ExceptAsksFn @e @r @a g)
                @(ExceptStep @e @m @a @b k)
                @(ExceptAsksFn @e @r @b h)
                (\env -> case eq env of MkExceptTEq e -> e)
            )
    mrAsksBindConst @a @b @g @k @my eq =
        MkExceptTEq
            ( mrAsksBindConst
                @r
                @m
                @(Either e a)
                @(Either e b)
                @(ExceptAsksFn @e @r @a g)
                @(ExceptStep @e @m @a @b k)
                @(UnExceptT my)
                (\env -> case eq env of MkExceptTEq e -> e)
            )

-- Lifting instance: WriterT w m

-- | Pair a reader projection with the current writer accumulator.
type WriterAsksFn :: forall (r :: Type) (a :: Type) (w :: Type). (r %U -> a) -> w -> r %U -> (a, w)
type WriterAsksFn @r @a @w g acc = \env -> '(g env, acc)

type instance
    ReaderAsksOp r (WriterT w m) a g =
        MkWriterT (\acc -> ReaderAsksOp r m (a, w) (WriterAsksFn @r @a @w g acc))
type instance
    ReaderLocalOp r (WriterT w m) a f mx =
        MkWriterT (\acc -> ReaderLocalOp r m (a, w) f (UnWriterT mx acc))

instance (LawfulMonadReader r m) => LawfulMonadReader r (WriterT w m) where
    mAsks g = MkWriterT (\acc -> mAsks (\env -> (g env, acc)))
    mLocal f (MkWriterT run) = MkWriterT (\acc -> mLocal f (run acc))
    mrLocalId @a @mx = MkWriterTEq (\acc -> mrLocalId @r @m @(a, w) @(UnWriterT mx acc))
    mrLocalComp @a @f @g @mx = MkWriterTEq (\acc -> mrLocalComp @r @m @(a, w) @f @g @(UnWriterT mx acc))
    mrAsksCong @a @f @g eq =
        MkWriterTEq
            ( \acc ->
                mrAsksCong
                    @r
                    @m
                    @(a, w)
                    @(WriterAsksFn @r @a @w f acc)
                    @(WriterAsksFn @r @a @w g acc)
                    (\env -> case eq env of Refl -> Refl)
            )
    mrLocalAsks @a @f @g =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @(a, w)
                    @(ReaderLocalOp r m (a, w) f (ReaderAsksOp r m (a, w) (WriterAsksFn @r @a @w g acc)))
                    @(ReaderAsksOp r m (a, w) (CompFun (WriterAsksFn @r @a @w g acc) f))
                    @(ReaderAsksOp r m (a, w) (WriterAsksFn @r @a @w (CompFun g f) acc))
                    (mrLocalAsks @r @m @(a, w) @f @(WriterAsksFn @r @a @w g acc))
                    ( mrAsksCong
                        @r
                        @m
                        @(a, w)
                        @(CompFun (WriterAsksFn @r @a @w g acc) f)
                        @(WriterAsksFn @r @a @w (CompFun g f) acc)
                        (\_ -> Refl)
                    )
            )
    mrAsksBindPure @a @b @g @k @h eq =
        MkWriterTEq
            ( \acc ->
                mrAsksBindPure
                    @r
                    @m
                    @(a, w)
                    @(b, w)
                    @(WriterAsksFn @r @a @w g acc)
                    @(WriterStep @w @m @a @b k)
                    @(WriterAsksFn @r @b @w h acc)
                    (\env -> case eq env of MkWriterTEq eqAcc -> eqAcc acc)
            )
    mrAsksBindConst @a @b @g @k @my eq =
        MkWriterTEq
            ( \acc ->
                mrAsksBindConst
                    @r
                    @m
                    @(a, w)
                    @(b, w)
                    @(WriterAsksFn @r @a @w g acc)
                    @(WriterStep @w @m @a @b k)
                    @(UnWriterT my acc)
                    (\env -> case eq env of MkWriterTEq eqAcc -> eqAcc acc)
            )
