{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Length-indexed purely functional Okasaki banker's double-ended queues
('Deque').

Every non-empty deque of length @>= 2@ ('DDeep') keeps both its @front@ and
@rear@ vectors strictly non-empty (@Vec a (Succ f)@ and @Vec a (Succ r)@)
together with a zero-bit length equality @(plus f r ~ m)@:

- 'headD' and 'lastD' are total and strictly O(1) worst-case on any
  @Deque (Succ n) a@.
- 'consD' and 'snocD' push to either end in O(1) time.
- 'unconsD' and 'unsnocD' pop from either end in O(1) amortized time,
  splitting the opposite side in half whenever one side would empty while
  at least two elements remain.
- 'reverseD' swaps front and rear in O(1) element moves.
-}
module Data.Deque.Dependent (
    -- * Length-indexed double-ended queue
    Deque (..),
    SomeDeque,
    emptyD,
    singletonD,
    nullD,
    lengthD,
    sizeD,

    -- * Double-ended operations
    consD,
    snocD,
    headD,
    lastD,
    unconsD,
    unsnocD,
    reverseD,
    mapD,

    -- * Vector and list conversions
    fromVecD,
    toVecD,
    fromListD,
    toListD,
) where

import Data.Kind (Type)
import Data.List.Dependent (append, reverseShunt)
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Nat.Dependent.Properties (plusComm, plusSucc, plusZero)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (
    Vec (..),
    appendVec,
    mapVec,
    packListVec,
    reverseVec,
    toListVec,
 )
import Prelude (Bool (..), Eq (..), Int, Show (..), showList, showString, (.))

{- Note [Symmetric non-empty front/rear Deque invariant]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'Deque n a' has three constructors:
- 'DEmpty' for @n = 0@,
- 'DSingle' for @n = 1@,
- 'DDeep' for @n = Succ (Succ m)@, storing retained @f@ and @r@ with zero-bit
  @(plus f r ~ m) =>@ and strict non-empty vectors @!(Vec a (Succ f))@ and
  @!(Vec a (Succ r))@ (with @rear@ stored in reverse order).

Because every 'DDeep' has at least one element at both ends, 'headD' and
'lastD' inspect only the head of @front@ or @rear@ in O(1) worst-case time.
When 'unconsD' or 'unsnocD' removes the sole element of one side while the
opposite side has length @Succ (Succ k)@, 'halfSplitNat' splits the opposite
vector into halves of lengths @Succ lo@ and @Succ hi@ (@lo + hi = k@) and
reverses the inner half to restore both non-empty ends in O(1) amortized time.
-}

-- | Length-indexed purely functional double-ended queue.
data Deque (n :: Nat) (a :: Type) where
    DEmpty :: Deque Zero a
    DSingle :: a -> Deque (Succ Zero) a
    DDeep ::
        forall {n :: Nat} {a :: Type}.
        foreach (f :: Nat) ->
        foreach (r :: Nat) ->
        (n ~ Succ (Succ (plus f r))) =>
        !(Vec a (Succ f)) ->
        !(Vec a (Succ r)) ->
        Deque n a

-- | Double-ended queue paired with its existential runtime length @n :: Nat@.
type SomeDeque a = some (n :: Nat) | Deque n a

instance (Eq a) => Eq (Deque n a) where
    d1 == d2 = toListD d1 == toListD d2

instance (Show a) => Show (Deque n a) where
    showsPrec _ d = showString "fromListD " . showList (toListD d)

data HalfNat (m :: Nat) where
    MkHalfNat ::
        forall {m :: Nat}.
        foreach (lo :: Nat) ->
        foreach (hi :: Nat) ->
        (plus lo hi ~ m) =>
        HalfNat m

halfSplitNat :: foreach (m :: Nat) -> HalfNat m
halfSplitNat Zero = MkHalfNat Zero Zero
halfSplitNat (Succ Zero) = MkHalfNat Zero (Succ Zero)
halfSplitNat (Succ (Succ m')) =
    case halfSplitNat m' of
        MkHalfNat lo hi ->
            case plusSucc lo hi of
                Refl -> MkHalfNat (Succ lo) (Succ hi)

splitVecAt :: forall (j :: Nat) {a}. foreach (k :: Nat) -> Vec a (plus k j) -> (Vec a k, Vec a j)
splitVecAt Zero xs = (VNil, xs)
splitVecAt (Succ k') (VCons x xs) =
    case splitVecAt @j k' xs of
        (pre, suf) -> (VCons x pre, suf)

-- | The empty double-ended queue of length 'Zero'.
emptyD :: forall a. Deque Zero a
emptyD = DEmpty

-- | Construct a single-element double-ended queue of length @Succ Zero@.
singletonD :: forall a. a -> Deque (Succ Zero) a
singletonD = DSingle

-- | Test whether a double-ended queue is empty in O(1).
nullD :: forall {n :: Nat} a. Deque n a -> Bool
nullD DEmpty = True
nullD (DSingle _) = False
nullD (DDeep _ _ _ _) = False

-- | Return the exact Peano length @n@ of a double-ended queue.
lengthD :: forall {n :: Nat} a. Deque n a -> Nat
lengthD DEmpty = Zero
lengthD (DSingle _) = Succ Zero
lengthD (DDeep f r _ _) = Succ (Succ (plus f r))

-- | Return the exact length of a double-ended queue as a machine 'Int'.
sizeD :: forall {n :: Nat} a. Deque n a -> Int
sizeD = natToInt . lengthD

-- | Prepend an element at the front of the deque in O(1) worst-case time.
consD :: forall {n :: Nat} a. a -> Deque n a -> Deque (Succ n) a
consD x DEmpty = DSingle x
consD x (DSingle y) = DDeep Zero Zero (VCons x VNil) (VCons y VNil)
consD x (DDeep f r front rear) = DDeep (Succ f) r (VCons x front) rear

-- | Append an element at the back of the deque in O(1) amortized time.
snocD :: forall {n :: Nat} a. Deque n a -> a -> Deque (Succ n) a
snocD DEmpty x = DSingle x
snocD (DSingle y) x = DDeep Zero Zero (VCons y VNil) (VCons x VNil)
snocD (DDeep f r front rear) x =
    case plusSucc f r of
        Refl -> DDeep f (Succ r) front (VCons x rear)

-- | Read the frontmost element of a non-empty deque in O(1) worst-case time.
headD :: forall {n :: Nat} a. Deque (Succ n) a -> a
headD (DSingle x) = x
headD (DDeep _ _ (VCons x _) _) = x

-- | Read the backmost element of a non-empty deque in O(1) worst-case time.
lastD :: forall {n :: Nat} a. Deque (Succ n) a -> a
lastD (DSingle x) = x
lastD (DDeep _ _ _ (VCons x _)) = x

-- | Pop the frontmost element in O(1) amortized time, rebalancing by halving if needed.
unconsD :: forall {n :: Nat} a. Deque (Succ n) a -> (a, Deque n a)
unconsD (DSingle x) = (x, DEmpty)
unconsD (DDeep (Succ f') r (VCons x front') rear) =
    (x, DDeep f' r front' rear)
unconsD (DDeep Zero Zero (VCons x VNil) (VCons y VNil)) =
    (x, DSingle y)
unconsD (DDeep Zero (Succ r') (VCons x VNil) rear) =
    case halfSplitNat r' of
        MkHalfNat lo hi ->
            case plusSucc lo hi of
                Refl ->
                    case splitVecAt @(Succ hi) (Succ lo) rear of
                        (newRear, innerHalf) ->
                            case plusComm hi lo of
                                Refl -> (x, DDeep hi lo (reverseVec innerHalf) newRear)

-- | Pop the backmost element in O(1) amortized time, rebalancing by halving if needed.
unsnocD :: forall {n :: Nat} a. Deque (Succ n) a -> (Deque n a, a)
unsnocD (DSingle x) = (DEmpty, x)
unsnocD (DDeep f (Succ r') front (VCons x rear')) =
    case plusSucc f r' of
        Refl -> (DDeep f r' front rear', x)
unsnocD (DDeep Zero Zero (VCons y VNil) (VCons x VNil)) =
    (DSingle y, x)
unsnocD (DDeep (Succ f') Zero front (VCons x VNil)) =
    case plusZero f' of
        Refl ->
            case halfSplitNat f' of
                MkHalfNat lo hi ->
                    case plusSucc lo hi of
                        Refl ->
                            case splitVecAt @(Succ hi) (Succ lo) front of
                                (newFront, innerHalf) ->
                                    (DDeep lo hi newFront (reverseVec innerHalf), x)

-- | Reverse the order of elements in a deque by swapping front and rear.
reverseD :: forall {n :: Nat} a. Deque n a -> Deque n a
reverseD DEmpty = DEmpty
reverseD (DSingle x) = DSingle x
reverseD (DDeep f r front rear) =
    case plusComm r f of
        Refl -> DDeep r f rear front

-- | Map a function over every element in a deque, preserving balance and length @n@.
mapD :: forall {n :: Nat} a b. (a -> b) -> Deque n a -> Deque n b
mapD _ DEmpty = DEmpty
mapD g (DSingle x) = DSingle (g x)
mapD g (DDeep f r front rear) = DDeep f r (mapVec g front) (mapVec g rear)

-- | Build a length-indexed deque from a 'Vec' of length @n@.
fromVecD :: forall a. foreach (n :: Nat) -> Vec a n -> Deque n a
fromVecD Zero VNil = DEmpty
fromVecD (Succ Zero) (VCons x VNil) = DSingle x
fromVecD (Succ (Succ m)) vec =
    case halfSplitNat m of
        MkHalfNat lo hi ->
            case plusSucc lo hi of
                Refl ->
                    case splitVecAt @(Succ hi) (Succ lo) vec of
                        (frontHalf, rearHalf) ->
                            DDeep lo hi frontHalf (reverseVec rearHalf)

-- | Flatten a deque into a length-indexed 'Vec' from front to back.
toVecD :: forall {n :: Nat} a. Deque n a -> Vec a n
toVecD DEmpty = VNil
toVecD (DSingle x) = VCons x VNil
toVecD (DDeep f r front rear) =
    case plusSucc f r of
        Refl -> appendVec front (reverseVec rear)

-- | Pack an ordinary list into an existentially length-indexed 'SomeDeque'.
fromListD :: forall a. [a] -> SomeDeque a
fromListD xs = case packListVec xs of
    Pair n vec -> Pair n (fromVecD n vec)

-- | Export all elements of a deque to an ordinary list from front to back in O(n) time.
toListD :: forall {n :: Nat} a. Deque n a -> [a]
toListD DEmpty = []
toListD (DSingle x) = [x]
toListD (DDeep _ _ front rear) =
    append (toListVec front) (reverseShunt (toListVec rear))
