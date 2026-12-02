{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Verified accumulating writer monad transformer ('WriterT') parameterized by
a lawful monoid ('LawfulMonoid'), with FunExt-free pointwise monad laws,
transformer lifting laws, and Writer algebraic laws ('tellMempty', 'tellAppend',
'listenPure', 'listenTell', 'passPureId').
-}
module Control.Monad.Trans.Writer.Dependent (
    -- * Lawful monoid bridge for writer logs
    MemptyOp,
    MappendOp,
    IsMempty,
    LawfulMonoid (..),

    -- * WriterT type and equivalence
    WriterT (..),
    runWriterT,
    execWriterT,
    UnWriterT,
    WriterTEq (..),
    RunWriterStep,
    WriterStep,
    WriterLiftCont,

    -- * Writer operations and type-level bridges
    tell,
    listen,
    pass,
    TellOp,
    TellSeq,
    ListenAccPair,
    ListenAccCont,
    ListenOp,
    PassAccPair,
    PassAccCont,
    PassOp,

    -- * Verified Writer algebraic laws
    tellMempty,
    tellAppend,
    listenPure,
    listenTell,
    passPureId,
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
import Data.Function.Dependent (id (..))
import Data.Kind (Type)
import Data.List.Dependent ((++) (..))
import Data.List.Dependent.Properties (appendAssoc, appendNilR)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusAssoc, plusZero)
import Data.Sigma.Dependent (Sigma (..))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (snd)

{- Note [Accumulating WriterT representation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'WriterT w m a' wraps an accumulator-passing transition @w -> m (a, w)@ whose
initial accumulator in 'runWriterT' is 'wMempty'. Compared to the naive
@m (a, w)@ representation, accumulating 'WriterT':
  1. Avoids O(n^2) left-nested log appends in long monadic chains.
  2. Composes with 'LawfulMonad' and 'LawfulMonadTrans' using erased
     continuations, so arbitrary stacks such as
     @WriterT [Nat] (StateT Nat (ReaderT Nat Identity))@ verify cleanly without
     function extensionality.
  3. Uses all three 'LawfulMonoid' laws ('wIdL', 'wIdR', 'wAssoc') directly in
     the Writer algebraic laws ('tellMempty', 'tellAppend', 'listenPure',
     'listenTell', 'passPureId').
-}

-- | Type-level monoid identity element for log type @w@.
type family MemptyOp (w :: Type) :: w

-- | Type-level monoid binary operation for log type @w@.
type family MappendOp (w :: Type) (x :: w) (y :: w) :: w

-- | Type-level predicate asserting that a log value equals 'MemptyOp'.
type IsMempty :: forall (w :: Type) -> w %U -> Type
type IsMempty w = \e -> e :~: MemptyOp w

-- | Verified monoid class providing runtime log operations and propositional monoid laws.
class LawfulMonoid (w :: Type) where
    -- | Identity log value.
    wMempty :: w

    -- | Retained witness connecting a runtime identity log value to 'MemptyOp'.
    wMemptyW :: Sigma w (IsMempty w)

    -- | Associative log concatenation.
    wMappend :: w -> w -> w

    -- | Left identity law: @mempty <> x == x@.
    wIdL :: foreach (x :: w) -> MappendOp w (MemptyOp w) x :~: x

    -- | Right identity law: @x <> mempty == x@.
    wIdR :: foreach (x :: w) -> MappendOp w x (MemptyOp w) :~: x

    -- | Associativity law: @(x <> y) <> z == x <> (y <> z)@.
    wAssoc ::
        foreach (x :: w) ->
        foreach (y :: w) ->
        foreach (z :: w) ->
        MappendOp w (MappendOp w x y) z :~: MappendOp w x (MappendOp w y z)

type instance MemptyOp [a] = '[]
type instance MappendOp [a] xs ys = xs ++ ys

instance LawfulMonoid [a] where
    wMempty = []
    wMemptyW =
        let nil :: [a]
            nil = []
         in Pair nil Refl
    wMappend = (++)
    wIdL _ = Refl
    wIdR = appendNilR
    wAssoc = appendAssoc

type instance MemptyOp Nat = Zero
type instance MappendOp Nat m n = plus m n

instance LawfulMonoid Nat where
    wMempty = Zero
    wMemptyW = Pair Zero Refl
    wMappend = plus
    wIdL _ = Refl
    wIdR = plusZero
    wAssoc = plusAssoc

{- Note [WriterT accumulator invariant and listen/pass]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'WriterT w m a' stores an accumulator-passing function @w -> m (a, w)@ so that
'tell' appends onto an incoming log without quadratic reassociation of 'mBind'.
'MkWriterT' is exported so monad-transformer stack instances (such as
@dependent-mtl@) can lift effects across 'WriterT'.

Intended writer computations constructed via 'mPure', 'mBind', 'tLift', 'tell',
'listen', and 'pass' satisfy the monoid-homomorphism invariant: running the
action from incoming log @acc@ equals running it from 'wMempty' and left-
prepending @acc@ onto the produced local log. 'listen' and 'pass' rely on this
invariant by executing the subcomputation from 'wMempty' to isolate its local
log before appending it onto @acc@. Arbitrary functions wrapped directly with
'MkWriterT' that inspect the incoming prefix @acc@ break that invariant and can
observe a different result under 'listen'.
-}

{- | Accumulating writer monad transformer threading a monoidal log @w@ over
monad @m@. See @Note [WriterT accumulator invariant and listen/pass]@: writer
computations are expected to depend on the incoming accumulator only by
appending their local log on the right.
-}
data WriterT (w :: Type) (m :: Type -> Type) (a :: Type) = MkWriterT (w -> m (a, w))

-- | Run a 'WriterT' computation starting from 'wMempty', returning @(result, log)@.
runWriterT :: forall w m a. (LawfulMonoid w) => WriterT w m a -> m (a, w)
runWriterT (MkWriterT f) = f wMempty

-- | Run a 'WriterT' computation and keep only the accumulated log.
execWriterT :: forall w m a. (LawfulMonoid w, LawfulMonad m) => WriterT w m a -> m w
execWriterT m = mMap snd (runWriterT m)

-- | Type-level projection of the accumulator-passing function inside 'WriterT'.
type family UnWriterT (x :: WriterT w m a) :: w %U -> m (a, w) where
    UnWriterT (MkWriterT f) = f

-- | Type-level pair unpacking step for 'WriterT' bind.
type family
    RunWriterStep
        (m :: Type -> Type)
        (w :: Type)
        (a :: Type)
        (b :: Type)
        (k :: a %U -> WriterT w m b)
        (p :: (a, w)) ::
        m (b, w)
    where
    RunWriterStep m w a b k '(aVal, acc) = UnWriterT (k aVal) acc

-- | Type-level lambda wrapping 'RunWriterStep' for 'BindOp'.
type WriterStep ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> WriterT w m b) -> (a, w) %U -> m (b, w)
type WriterStep @w @m @a @b k = \p -> RunWriterStep m w a b k p

-- | Type-level lift continuation pairing each result with the current accumulator @acc@.
type WriterLiftCont :: forall (w :: Type) (m :: Type -> Type) (a :: Type). w -> a %U -> m (a, w)
type WriterLiftCont @w @m @a acc = \x -> PureOp m (a, w) '(x, acc)

-- | Pointwise setoid equivalence on 'WriterT' computations (no FunExt axiom).
data WriterTEq (w :: Type) (m :: Type -> Type) (a :: Type) (x :: WriterT w m a) (y :: WriterT w m a) where
    MkWriterTEq ::
        forall {w} {m :: Type -> Type} {a} {x :: WriterT w m a} {y :: WriterT w m a}.
        (foreach (acc :: w) -> MonadEq m (a, w) (UnWriterT x acc) (UnWriterT y acc)) ->
        WriterTEq w m a x y

type instance MonadEq (WriterT w m) a x y = WriterTEq w m a x y
type instance PureOp (WriterT w m) a x = MkWriterT (\acc -> PureOp m (a, w) '(x, acc))
type instance
    BindOp (WriterT w m) a b mx k =
        MkWriterT (\acc -> BindOp m (a, w) (b, w) (UnWriterT mx acc) (WriterStep @w @m @a @b k))
type instance
    LiftOp (WriterT w) m a mx =
        MkWriterT (\acc -> BindOp m a (a, w) mx (WriterLiftCont @w @m @a acc))

instance (LawfulMonad m) => LawfulMonad (WriterT w m) where
    mPure x = MkWriterT (\acc -> mPure (x, acc))
    mBind (MkWriterT f) k =
        MkWriterT (\acc -> mBind (f acc) (\(x, acc') -> case k x of MkWriterT g -> g acc'))
    mRefl @a @x = MkWriterTEq (\acc -> mRefl @m @(a, w) @(UnWriterT x acc))
    mSym @a @x @y (MkWriterTEq eq) =
        MkWriterTEq (\acc -> mSym @m @(a, w) @(UnWriterT x acc) @(UnWriterT y acc) (eq acc))
    mTrans @a @x @y @z (MkWriterTEq eq1) (MkWriterTEq eq2) =
        MkWriterTEq
            (\acc -> mTrans @m @(a, w) @(UnWriterT x acc) @(UnWriterT y acc) @(UnWriterT z acc) (eq1 acc) (eq2 acc))
    mBindCongL @a @b @mx @my @k (MkWriterTEq eq) =
        MkWriterTEq
            (\acc -> mBindCongL @m @(a, w) @(b, w) @(UnWriterT mx acc) @(UnWriterT my acc) @(WriterStep @w @m @a @b k) (eq acc))
    mBindCong @a @b @my @f @g mx = case mx of
        MkWriterT fn -> \(MkWriterTEq eq) fg ->
            MkWriterTEq
                ( \acc ->
                    mBindCong
                        @m
                        @(a, w)
                        @(b, w)
                        @(UnWriterT my acc)
                        @(WriterStep @w @m @a @b f)
                        @(WriterStep @w @m @a @b g)
                        (fn acc)
                        (eq acc)
                        ( \p -> case p of
                            (x, acc') -> case fg x of
                                MkWriterTEq eqK -> eqK acc'
                        )
                )
    mLeftId @a @b @x @k =
        MkWriterTEq (\acc -> mLeftId @m @(a, w) @(b, w) @'(x, acc) @(WriterStep @w @m @a @b k))
    mRightId @a mx = case mx of
        MkWriterT fn ->
            MkWriterTEq
                ( \acc ->
                    mTrans
                        @m
                        @(a, w)
                        @(BindOp m (a, w) (a, w) (fn acc) (WriterStep @w @m @a @a (PureFun (WriterT w m) a)))
                        @(BindOp m (a, w) (a, w) (fn acc) (PureFun m (a, w)))
                        @(fn acc)
                        ( mBindCong
                            @m
                            @(a, w)
                            @(a, w)
                            @(fn acc)
                            @(WriterStep @w @m @a @a (PureFun (WriterT w m) a))
                            @(PureFun m (a, w))
                            (fn acc)
                            (mRefl @m @(a, w) @(fn acc))
                            (\p -> case p of (x, acc') -> mRefl @m @(a, w) @(PureOp m (a, w) '(x, acc')))
                        )
                        (mRightId @m @(a, w) (fn acc))
                )
    mAssoc @a @b @c @f @g mx = case mx of
        MkWriterT fn ->
            MkWriterTEq
                ( \acc ->
                    mTrans
                        @m
                        @(c, w)
                        @(BindOp m (b, w) (c, w) (BindOp m (a, w) (b, w) (fn acc) (WriterStep @w @m @a @b f)) (WriterStep @w @m @b @c g))
                        @(BindOp m (a, w) (c, w) (fn acc) (BindComp @m @(a, w) @(b, w) @(c, w) (WriterStep @w @m @a @b f) (WriterStep @w @m @b @c g)))
                        @(BindOp m (a, w) (c, w) (fn acc) (WriterStep @w @m @a @c (BindComp @(WriterT w m) @a @b @c f g)))
                        (mAssoc @m @(a, w) @(b, w) @(c, w) @(WriterStep @w @m @a @b f) @(WriterStep @w @m @b @c g) (fn acc))
                        ( mBindCong
                            @m
                            @(a, w)
                            @(c, w)
                            @(fn acc)
                            @(BindComp @m @(a, w) @(b, w) @(c, w) (WriterStep @w @m @a @b f) (WriterStep @w @m @b @c g))
                            @(WriterStep @w @m @a @c (BindComp @(WriterT w m) @a @b @c f g))
                            (fn acc)
                            (mRefl @m @(a, w) @(fn acc))
                            ( \p -> case p of
                                (x, acc') ->
                                    mRefl
                                        @m
                                        @(c, w)
                                        @(BindOp m (b, w) (c, w) (UnWriterT (f x) acc') (WriterStep @w @m @b @c g))
                            )
                        )
                )

instance LawfulMonadTrans (WriterT w) where
    tLift mx = MkWriterT (\acc -> mBind mx (\x -> mPure (x, acc)))
    liftReturn @m @a @x =
        MkWriterTEq (\acc -> mLeftId @m @a @(a, w) @x @(WriterLiftCont @w @m @a acc))
    liftBind @m @a @b @k mx =
        MkWriterTEq
            ( \acc ->
                mTrans
                    @m
                    @(b, w)
                    @(BindOp m b (b, w) (BindOp m a b mx k) (WriterLiftCont @w @m @b acc))
                    @(BindOp m a (b, w) mx (BindComp @m @a @b @(b, w) k (WriterLiftCont @w @m @b acc)))
                    @(BindOp m (a, w) (b, w) (BindOp m a (a, w) mx (WriterLiftCont @w @m @a acc)) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k)))
                    (mAssoc @m @a @b @(b, w) @k @(WriterLiftCont @w @m @b acc) mx)
                    ( mSym
                        @m
                        @(b, w)
                        @(BindOp m (a, w) (b, w) (BindOp m a (a, w) mx (WriterLiftCont @w @m @a acc)) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k)))
                        @(BindOp m a (b, w) mx (BindComp @m @a @b @(b, w) k (WriterLiftCont @w @m @b acc)))
                        ( mTrans
                            @m
                            @(b, w)
                            @(BindOp m (a, w) (b, w) (BindOp m a (a, w) mx (WriterLiftCont @w @m @a acc)) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k)))
                            @(BindOp m a (b, w) mx (BindComp @m @a @(a, w) @(b, w) (WriterLiftCont @w @m @a acc) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k))))
                            @(BindOp m a (b, w) mx (BindComp @m @a @b @(b, w) k (WriterLiftCont @w @m @b acc)))
                            ( mAssoc
                                @m
                                @a
                                @(a, w)
                                @(b, w)
                                @(WriterLiftCont @w @m @a acc)
                                @(WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k))
                                mx
                            )
                            ( mBindCong
                                @m
                                @a
                                @(b, w)
                                @mx
                                @(BindComp @m @a @(a, w) @(b, w) (WriterLiftCont @w @m @a acc) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k)))
                                @(BindComp @m @a @b @(b, w) k (WriterLiftCont @w @m @b acc))
                                mx
                                (mRefl @m @a @mx)
                                ( \x ->
                                    mLeftId
                                        @m
                                        @(a, w)
                                        @(b, w)
                                        @'(x, acc)
                                        @(WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k))
                                )
                            )
                        )
                    )
            )

-- | Append log entry @w1@ onto the accumulated writer log.
tell :: forall w m. (LawfulMonoid w, LawfulMonad m) => w -> WriterT w m ()
tell w1 = MkWriterT (\acc -> mPure ((), wMappend acc w1))

{- | Run a 'WriterT' computation from 'wMempty' to isolate its local log, return
@(result, localLog)@, and append @localLog@ onto the incoming accumulator.
Requires the computation to satisfy the writer accumulator invariant (as built
from 'mPure', 'mBind', 'tLift', 'tell', 'listen', and 'pass').
-}
listen :: forall w m a. (LawfulMonoid w, LawfulMonad m) => WriterT w m a -> WriterT w m (a, w)
listen (MkWriterT f) =
    MkWriterT (\acc -> mBind (f wMempty) (\(x, wLog) -> mPure ((x, wLog), wMappend acc wLog)))

{- | Run a 'WriterT' computation from 'wMempty' to produce @(result, f)@ and a
local log @wLog@, then append @f wLog@ onto the incoming accumulator.
Requires the computation to satisfy the writer accumulator invariant.
-}
pass :: forall w m a. (LawfulMonoid w, LawfulMonad m) => WriterT w m (a, w -> w) -> WriterT w m a
pass (MkWriterT f) =
    MkWriterT (\acc -> mBind (f wMempty) (\((x, g), wLog) -> mPure (x, wMappend acc (g wLog))))

-- | Type-level bridge for 'tell'.
type TellOp :: forall (w :: Type) (m :: Type -> Type). w -> WriterT w m ()
type TellOp @w @m w1 = MkWriterT (\acc -> PureOp m ((), w) '( '(), MappendOp w acc w1))

-- | Constant continuation ignoring @()@ for sequencing after 'tell'.
type TellSeq :: forall (w :: Type) (m :: Type -> Type) (a :: Type). WriterT w m a -> () %U -> WriterT w m a
type TellSeq @w @m @a mx = \_ -> mx

-- | Type-level pair combiner for 'listen'.
type family ListenAccPair (w :: Type) (a :: Type) (acc :: w) (p :: (a, w)) :: ((a, w), w) where
    ListenAccPair w a acc '(x, wLog) = '( '(x, wLog), MappendOp w acc wLog)

-- | Type-level continuation for 'listen'.
type ListenAccCont :: forall (w :: Type) (m :: Type -> Type) (a :: Type). w -> (a, w) %U -> m ((a, w), w)
type ListenAccCont @w @m @a acc = \p -> PureOp m ((a, w), w) (ListenAccPair w a acc p)

-- | Type-level bridge for 'listen'.
type ListenOp :: forall (w :: Type) (m :: Type -> Type) (a :: Type). WriterT w m a -> WriterT w m (a, w)
type ListenOp @w @m @a mx =
    MkWriterT (\acc -> BindOp m (a, w) ((a, w), w) (UnWriterT mx (MemptyOp w)) (ListenAccCont @w @m @a acc))

-- | Type-level pair transformer for 'pass'.
type family PassAccPair (w :: Type) (a :: Type) (acc :: w) (p :: ((a, w %U -> w), w)) :: (a, w) where
    PassAccPair w a acc '( '(x, g), wLog) = '(x, MappendOp w acc (g wLog))

-- | Type-level continuation for 'pass'.
type PassAccCont ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type).
    w -> ((a, w %U -> w), w) %U -> m (a, w)
type PassAccCont @w @m @a acc = \p -> PureOp m (a, w) (PassAccPair w a acc p)

-- | Type-level bridge for 'pass'.
type PassOp ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type).
    WriterT w m (a, w %U -> w) -> WriterT w m a
type PassOp @w @m @a mx =
    MkWriterT (\acc -> BindOp m ((a, w %U -> w), w) (a, w) (UnWriterT mx (MemptyOp w)) (PassAccCont @w @m @a acc))

-- | Writer law: @tell mempty == pure ()@.
tellMempty ::
    forall w m.
    (LawfulMonoid w, LawfulMonad m) =>
    MonadEq (WriterT w m) () (TellOp @w @m (MemptyOp w)) (PureOp (WriterT w m) () '())
tellMempty =
    MkWriterTEq
        ( \acc -> case wIdR @w acc of
            Refl -> mRefl @m @((), w) @(PureOp m ((), w) '( '(), acc))
        )

-- | Writer law: @tell w1 >> tell w2 == tell (w1 <> w2)@.
tellAppend ::
    forall w m.
    (LawfulMonoid w, LawfulMonad m) =>
    foreach (w1 :: w) ->
    foreach (w2 :: w) ->
    MonadEq
        (WriterT w m)
        ()
        (BindOp (WriterT w m) () () (TellOp @w @m w1) (TellSeq @w @m @() (TellOp @w @m w2)))
        (TellOp @w @m (MappendOp w w1 w2))
tellAppend w1 w2 =
    MkWriterTEq
        ( \acc -> case wAssoc @w acc w1 w2 of
            Refl ->
                mLeftId
                    @m
                    @((), w)
                    @((), w)
                    @'( '(), MappendOp w acc w1)
                    @(WriterStep @w @m @() @() (TellSeq @w @m @() (TellOp @w @m w2)))
        )

-- | Writer law: @listen (pure x) == pure (x, mempty)@.
listenPure ::
    forall w m a (x :: a).
    (LawfulMonoid w, LawfulMonad m) =>
    MonadEq
        (WriterT w m)
        (a, w)
        (ListenOp @w @m @a (PureOp (WriterT w m) a x))
        (PureOp (WriterT w m) (a, w) '(x, MemptyOp w))
listenPure =
    MkWriterTEq
        ( \acc -> case wIdR @w acc of
            Refl ->
                mLeftId @m @(a, w) @((a, w), w) @'(x, MemptyOp w) @(ListenAccCont @w @m @a acc)
        )

-- | Writer law: @listen (tell w1) == tell w1 >> pure ((), w1)@.
listenTell ::
    forall w m.
    (LawfulMonoid w, LawfulMonad m) =>
    foreach (w1 :: w) ->
    MonadEq
        (WriterT w m)
        ((), w)
        (ListenOp @w @m @() (TellOp @w @m w1))
        (BindOp (WriterT w m) () ((), w) (TellOp @w @m w1) (TellSeq @w @m @((), w) (PureOp (WriterT w m) ((), w) '( '(), w1))))
listenTell w1 =
    MkWriterTEq
        ( \acc -> case wIdL @w w1 of
            Refl ->
                mTrans
                    @m
                    @(((), w), w)
                    @(BindOp m ((), w) (((), w), w) (PureOp m ((), w) '( '(), w1)) (ListenAccCont @w @m @() acc))
                    @(PureOp m (((), w), w) '( '( '(), w1), MappendOp w acc w1))
                    @(BindOp m ((), w) (((), w), w) (PureOp m ((), w) '( '(), MappendOp w acc w1)) (WriterStep @w @m @() @((), w) (TellSeq @w @m @((), w) (PureOp (WriterT w m) ((), w) '( '(), w1)))))
                    (mLeftId @m @((), w) @(((), w), w) @'( '(), w1) @(ListenAccCont @w @m @() acc))
                    ( mSym
                        @m
                        @(((), w), w)
                        @(BindOp m ((), w) (((), w), w) (PureOp m ((), w) '( '(), MappendOp w acc w1)) (WriterStep @w @m @() @((), w) (TellSeq @w @m @((), w) (PureOp (WriterT w m) ((), w) '( '(), w1)))))
                        @(PureOp m (((), w), w) '( '( '(), w1), MappendOp w acc w1))
                        ( mLeftId
                            @m
                            @((), w)
                            @(((), w), w)
                            @'( '(), MappendOp w acc w1)
                            @(WriterStep @w @m @() @((), w) (TellSeq @w @m @((), w) (PureOp (WriterT w m) ((), w) '( '(), w1))))
                        )
                    )
        )

-- | Writer law: @pass (pure (x, id)) == pure x@.
passPureId ::
    forall w m a (x :: a).
    (LawfulMonoid w, LawfulMonad m) =>
    MonadEq
        (WriterT w m)
        a
        (PassOp @w @m @a (PureOp (WriterT w m) (a, w %U -> w) '(x, id)))
        (PureOp (WriterT w m) a x)
passPureId =
    MkWriterTEq
        ( \acc -> case wIdR @w acc of
            Refl ->
                mLeftId @m @((a, w %U -> w), w) @(a, w) @'( '(x, id), MemptyOp w) @(PassAccCont @w @m @a acc)
        )
