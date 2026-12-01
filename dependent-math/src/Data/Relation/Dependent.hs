{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Matchability-polymorphic binary relations, order and equivalence bundles,
comparator-driven total orders, and impredicative Leibniz equality.
-}
module Data.Relation.Dependent (
    -- * Binary relations and relational properties
    Rel,
    Reflexive,
    Symmetric,
    Transitive,
    Antisymmetric,
    Irreflexive,
    TotalRel,
    Trichotomy (..),
    Trichotomous,

    -- * Relation bundles
    EquivalenceBundle (..),
    PreorderBundle (..),
    PartialOrderBundle (..),
    eqEquivalence,
    lePreorder,
    lePartialOrder,
    leTotal,

    -- * Comparator-driven total orders
    OrdW (..),
    NotGT (..),
    ordW,
    ordWToOrdering (..),
    IsTotalOrder (..),
    TotalOrderBundle (..),
    compareBool (..),
    compareOrdering (..),
    compareNatRefl,
    compareNatEq,
    natIsTotalOrder,
    natTotalOrder,
    boolIsTotalOrder,
    boolTotalOrder,
    orderingIsTotalOrder,
    orderingTotalOrder,

    -- * Impredicative Leibniz equality
    Leibniz,
    leibnizRefl,
    leibnizSymAt,
    leibnizSym,
    leibnizTrans,
    eqToLeibniz,
    leibnizToEq,
) where

import Data.Decision (Not)
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..), compareNat (..))
import Data.Nat.Dependent.Properties (
    compareNatFlip,
    compareNatTrans,
    leAntisym,
    leRefl,
    leTrans,
 )
import Data.Ord.Dependent (Ordering (..), flipOrdering (..))
import Data.Relation.Dependent.Internal (compareBool (..), compareOrdering (..))
import Data.Type.Equality.Dependent (Matchability, U, cong, sym, trans, (:~:) (Refl))
import Prelude (Bool (..), Either (..))

-- | A binary relation on @a@ allowing both matchable and unmatchable definitions.
type Rel (a :: Type) = a %U -> a %U -> Type

-- | Reflexivity of a binary relation.
type Reflexive :: forall a {m1 :: Matchability} {m2 :: Matchability}. (a %m1 -> a %m2 -> Type) -> Type
type Reflexive @a r = foreach (x :: a) -> r x x

-- | Symmetry of a binary relation.
type Symmetric :: forall a {m1 :: Matchability} {m2 :: Matchability}. (a %m1 -> a %m2 -> Type) -> Type
type Symmetric @a r = forall {x :: a} {y :: a}. r x y -> r y x

-- | Transitivity of a binary relation.
type Transitive :: forall a {m1 :: Matchability} {m2 :: Matchability}. (a %m1 -> a %m2 -> Type) -> Type
type Transitive @a r = forall {x :: a} {y :: a} {z :: a}. r x y -> r y z -> r x z

-- | Antisymmetry of a binary relation with respect to propositional equality.
type Antisymmetric :: forall a {m1 :: Matchability} {m2 :: Matchability}. (a %m1 -> a %m2 -> Type) -> Type
type Antisymmetric @a r = forall {x :: a} {y :: a}. r x y -> r y x -> x :~: y

-- | Irreflexivity of a binary relation.
type Irreflexive :: forall a {m1 :: Matchability} {m2 :: Matchability}. (a %m1 -> a %m2 -> Type) -> Type
type Irreflexive @a r = forall {x :: a}. Not (r x x)

-- | Totality (connexity) of a binary relation.
type TotalRel :: forall a {m1 :: Matchability} {m2 :: Matchability}. (a %m1 -> a %m2 -> Type) -> Type
type TotalRel @a r = foreach (x :: a) -> foreach (y :: a) -> Either (r x y) (r y x)

-- | Trichotomy witness for a strict relation @lt@: less, equal, or greater.
type Trichotomy :: forall {a} {m :: Matchability}. (a %m -> (a %m -> Type)) -> a -> a -> Type
data Trichotomy lt x y where
    TriLT :: forall {a} {m :: Matchability} {lt :: a %m -> (a %m -> Type)} {x :: a} {y :: a}. lt x y -> Trichotomy lt x y
    TriEQ :: forall {a} {m :: Matchability} {lt :: a %m -> (a %m -> Type)} {x :: a} {y :: a}. x :~: y -> Trichotomy lt x y
    TriGT :: forall {a} {m :: Matchability} {lt :: a %m -> (a %m -> Type)} {x :: a} {y :: a}. lt y x -> Trichotomy lt x y

-- | Trichotomy decision for a strict relation.
type Trichotomous :: forall a {m :: Matchability}. (a %m -> (a %m -> Type)) -> Type
type Trichotomous @a lt = foreach (x :: a) -> foreach (y :: a) -> Trichotomy lt x y

-- | Bundle witnessing that @r@ is an equivalence relation on @a@.
type EquivalenceBundle :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> (a %m -> Type)) -> Type
data EquivalenceBundle a r where
    MkEquivalence ::
        forall (a :: Type) {m :: Matchability} (r :: a %m -> (a %m -> Type)).
        Reflexive @a r ->
        Symmetric @a r ->
        Transitive @a r ->
        EquivalenceBundle a r

-- | Bundle witnessing that @r@ is a preorder on @a@.
type PreorderBundle :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> (a %m -> Type)) -> Type
data PreorderBundle a r where
    MkPreorder ::
        forall (a :: Type) {m :: Matchability} (r :: a %m -> (a %m -> Type)).
        Reflexive @a r ->
        Transitive @a r ->
        PreorderBundle a r

-- | Bundle witnessing that @r@ is a partial order on @a@.
type PartialOrderBundle :: forall (a :: Type) -> forall {m :: Matchability}. (a %m -> (a %m -> Type)) -> Type
data PartialOrderBundle a r where
    MkPartialOrder ::
        forall (a :: Type) {m :: Matchability} (r :: a %m -> (a %m -> Type)).
        Reflexive @a r ->
        Transitive @a r ->
        Antisymmetric @a r ->
        PartialOrderBundle a r

-- | Propositional equality '(:~:)' is an equivalence relation.
eqEquivalence :: forall a. EquivalenceBundle a (:~:)
eqEquivalence = MkEquivalence (\_ -> Refl) sym trans

-- | Peano 'LE' is a preorder.
lePreorder :: PreorderBundle Nat LE
lePreorder = MkPreorder leRefl leTrans

-- | Peano 'LE' is a partial order.
lePartialOrder :: PartialOrderBundle Nat LE
lePartialOrder = MkPartialOrder leRefl leTrans leAntisym

-- | Peano 'LE' is total: for every @m@ and @n@, either @LE m n@ or @LE n m@.
leTotal :: TotalRel @Nat LE
leTotal Zero _ = Left LEZero
leTotal (Succ _) Zero = Right LEZero
leTotal (Succ m) (Succ n) = case leTotal m n of
    Left mn -> Left (LESucc mn)
    Right nm -> Right (LESucc nm)

-- | Runtime witness indexed by a comparison outcome.
data OrdW (o :: Ordering) where
    LTW :: OrdW LT
    EQW :: OrdW EQ
    GTW :: OrdW GT

-- | Witness that a comparison outcome is not 'GT' (either 'LT' or 'EQ').
data NotGT (o :: Ordering) where
    IsLT :: NotGT LT
    IsEQ :: NotGT EQ

-- | Reflect a runtime 'Ordering' into an indexed 'OrdW' witness.
ordW :: foreach (o :: Ordering) -> OrdW o
ordW LT = LTW
ordW EQ = EQW
ordW GT = GTW

-- | Forget the type-level index of an 'OrdW' witness to obtain an 'Ordering'.
ordWToOrdering :: forall {o :: Ordering}. OrdW o -> Ordering
ordWToOrdering LTW = LT
ordWToOrdering EQW = EQ
ordWToOrdering GTW = GT

{- | Laws witnessing that a three-way comparator @cmp :: a %U -> a %U -> Ordering@
defines a total order on @a@.
-}
data IsTotalOrder (cmp :: a %U -> a %U -> Ordering) where
    MkIsTotalOrder ::
        (foreach (x :: a) -> cmp x x :~: EQ) ->
        (foreach (x :: a) -> foreach (y :: a) -> cmp x y :~: EQ -> x :~: y) ->
        ( forall {o :: Ordering}.
          foreach (x :: a) ->
          foreach (y :: a) ->
          cmp x y :~: o ->
          cmp y x :~: flipOrdering o
        ) ->
        ( forall {o :: Ordering}.
          foreach (x :: a) ->
          foreach (y :: a) ->
          foreach (z :: a) ->
          cmp x y :~: o ->
          cmp y z :~: o ->
          cmp x z :~: o
        ) ->
        IsTotalOrder cmp

{- | First-class total order pairing a runtime decision procedure @OrdW (cmp x y)@
with its curried 'IsTotalOrder' laws. Packing an existential @cmp@ alongside an
indexed runtime evaluator avoids function-valued @foreach@ constructor fields
and stays curried.
-}
data TotalOrderBundle a where
    MkTotalOrder ::
        forall a (cmp :: a %U -> a %U -> Ordering).
        (foreach (x :: a) -> foreach (y :: a) -> OrdW (cmp x y)) ->
        IsTotalOrder cmp ->
        TotalOrderBundle a

-- | Reflexivity of 'compareNat'.
compareNatRefl :: foreach (n :: Nat) -> compareNat n n :~: EQ
compareNatRefl Zero = Refl
compareNatRefl (Succ n) = compareNatRefl n

-- | 'EQ' from 'compareNat' implies propositional equality.
compareNatEq ::
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    compareNat m n :~: EQ ->
    m :~: n
compareNatEq Zero Zero Refl = Refl
compareNatEq Zero (Succ _) eq = case eq of {}
compareNatEq (Succ _) Zero eq = case eq of {}
compareNatEq (Succ m) (Succ n) eq = cong Succ (compareNatEq m n eq)

-- | Total order laws for 'compareNat'.
natIsTotalOrder :: IsTotalOrder compareNat
natIsTotalOrder =
    MkIsTotalOrder
        compareNatRefl
        compareNatEq
        compareNatFlip
        compareNatTrans

-- | Bundled total order for Peano 'Nat'.
natTotalOrder :: TotalOrderBundle Nat
natTotalOrder = MkTotalOrder (\x y -> ordW (compareNat x y)) natIsTotalOrder

compareBoolRefl :: foreach (b :: Bool) -> compareBool b b :~: EQ
compareBoolRefl False = Refl
compareBoolRefl True = Refl

compareBoolEq ::
    foreach (x :: Bool) ->
    foreach (y :: Bool) ->
    compareBool x y :~: EQ ->
    x :~: y
compareBoolEq False False Refl = Refl
compareBoolEq False True eq = case eq of {}
compareBoolEq True False eq = case eq of {}
compareBoolEq True True Refl = Refl

compareBoolFlip ::
    forall {o :: Ordering}.
    foreach (x :: Bool) ->
    foreach (y :: Bool) ->
    compareBool x y :~: o ->
    compareBool y x :~: flipOrdering o
compareBoolFlip False False Refl = Refl
compareBoolFlip False True Refl = Refl
compareBoolFlip True False Refl = Refl
compareBoolFlip True True Refl = Refl

compareBoolTrans ::
    forall {o :: Ordering}.
    foreach (x :: Bool) ->
    foreach (y :: Bool) ->
    foreach (z :: Bool) ->
    compareBool x y :~: o ->
    compareBool y z :~: o ->
    compareBool x z :~: o
compareBoolTrans False False False Refl Refl = Refl
compareBoolTrans True True True Refl Refl = Refl
compareBoolTrans False False True ab bc = case trans ab (sym bc) of {}
compareBoolTrans False True False ab bc = case trans ab (sym bc) of {}
compareBoolTrans False True True ab bc = case trans ab (sym bc) of {}
compareBoolTrans True False False ab bc = case trans ab (sym bc) of {}
compareBoolTrans True False True ab bc = case trans ab (sym bc) of {}
compareBoolTrans True True False ab bc = case trans ab (sym bc) of {}

-- | Total order laws for 'compareBool'.
boolIsTotalOrder :: IsTotalOrder compareBool
boolIsTotalOrder =
    MkIsTotalOrder
        compareBoolRefl
        compareBoolEq
        compareBoolFlip
        compareBoolTrans

-- | Bundled total order for 'Bool'.
boolTotalOrder :: TotalOrderBundle Bool
boolTotalOrder = MkTotalOrder (\x y -> ordW (compareBool x y)) boolIsTotalOrder

compareOrderingRefl :: foreach (o :: Ordering) -> compareOrdering o o :~: EQ
compareOrderingRefl LT = Refl
compareOrderingRefl EQ = Refl
compareOrderingRefl GT = Refl

compareOrderingEq ::
    foreach (x :: Ordering) ->
    foreach (y :: Ordering) ->
    compareOrdering x y :~: EQ ->
    x :~: y
compareOrderingEq LT LT Refl = Refl
compareOrderingEq LT EQ eq = case eq of {}
compareOrderingEq LT GT eq = case eq of {}
compareOrderingEq EQ LT eq = case eq of {}
compareOrderingEq EQ EQ Refl = Refl
compareOrderingEq EQ GT eq = case eq of {}
compareOrderingEq GT LT eq = case eq of {}
compareOrderingEq GT EQ eq = case eq of {}
compareOrderingEq GT GT Refl = Refl

compareOrderingFlip ::
    forall {o :: Ordering}.
    foreach (x :: Ordering) ->
    foreach (y :: Ordering) ->
    compareOrdering x y :~: o ->
    compareOrdering y x :~: flipOrdering o
compareOrderingFlip LT LT Refl = Refl
compareOrderingFlip LT EQ Refl = Refl
compareOrderingFlip LT GT Refl = Refl
compareOrderingFlip EQ LT Refl = Refl
compareOrderingFlip EQ EQ Refl = Refl
compareOrderingFlip EQ GT Refl = Refl
compareOrderingFlip GT LT Refl = Refl
compareOrderingFlip GT EQ Refl = Refl
compareOrderingFlip GT GT Refl = Refl

compareOrderingTrans ::
    forall {o :: Ordering}.
    foreach (x :: Ordering) ->
    foreach (y :: Ordering) ->
    foreach (z :: Ordering) ->
    compareOrdering x y :~: o ->
    compareOrdering y z :~: o ->
    compareOrdering x z :~: o
compareOrderingTrans LT LT LT Refl Refl = Refl
compareOrderingTrans LT EQ GT Refl Refl = Refl
compareOrderingTrans EQ EQ EQ Refl Refl = Refl
compareOrderingTrans GT EQ LT Refl Refl = Refl
compareOrderingTrans GT GT GT Refl Refl = Refl
compareOrderingTrans x y z ab bc = case (x, y, z) of
    (LT, LT, EQ) -> case trans ab (sym bc) of {}
    (LT, LT, GT) -> case trans ab (sym bc) of {}
    (LT, EQ, LT) -> case trans ab (sym bc) of {}
    (LT, EQ, EQ) -> case trans ab (sym bc) of {}
    (LT, GT, LT) -> case trans ab (sym bc) of {}
    (LT, GT, EQ) -> case trans ab (sym bc) of {}
    (LT, GT, GT) -> case trans ab (sym bc) of {}
    (EQ, LT, LT) -> case trans ab (sym bc) of {}
    (EQ, LT, EQ) -> case trans ab (sym bc) of {}
    (EQ, LT, GT) -> case trans ab (sym bc) of {}
    (EQ, EQ, LT) -> case trans ab (sym bc) of {}
    (EQ, EQ, GT) -> case trans ab (sym bc) of {}
    (EQ, GT, LT) -> case trans ab (sym bc) of {}
    (EQ, GT, EQ) -> case trans ab (sym bc) of {}
    (EQ, GT, GT) -> case trans ab (sym bc) of {}
    (GT, LT, LT) -> case trans ab (sym bc) of {}
    (GT, LT, EQ) -> case trans ab (sym bc) of {}
    (GT, LT, GT) -> case trans ab (sym bc) of {}
    (GT, EQ, EQ) -> case trans ab (sym bc) of {}
    (GT, EQ, GT) -> case trans ab (sym bc) of {}
    (GT, GT, LT) -> case trans ab (sym bc) of {}
    (GT, GT, EQ) -> case trans ab (sym bc) of {}

-- | Total order laws for 'compareOrdering'.
orderingIsTotalOrder :: IsTotalOrder compareOrdering
orderingIsTotalOrder =
    MkIsTotalOrder
        compareOrderingRefl
        compareOrderingEq
        compareOrderingFlip
        compareOrderingTrans

-- | Bundled total order for 'Ordering'.
orderingTotalOrder :: TotalOrderBundle Ordering
orderingTotalOrder = MkTotalOrder (\x y -> ordW (compareOrdering x y)) orderingIsTotalOrder

{- | Impredicative Leibniz equality over arbitrary unmatchable predicates
@p :: a %U -> Type@.
-}
type Leibniz :: forall a. a -> a -> Type
type Leibniz @a x y = forall (p :: a %U -> Type). p x -> p y

-- | Reflexivity of Leibniz equality.
leibnizRefl :: forall {a} (x :: a). Leibniz x x
leibnizRefl px = px

-- | Symmetry of Leibniz equality specialized at a predicate @p@.
leibnizSymAt ::
    forall {a} (x :: a) (y :: a) (p :: a %U -> Type).
    Leibniz x y -> p y -> p x
leibnizSymAt xy = xy @(\z -> p z -> p x) (\px -> px)

-- | Symmetry of Leibniz equality.
leibnizSym :: forall {a} (x :: a) (y :: a). Leibniz x y -> Leibniz y x
leibnizSym xy = leibnizSymAt @x @y xy

-- | Transitivity of Leibniz equality.
leibnizTrans ::
    forall {a} (x :: a) (y :: a) (z :: a).
    Leibniz x y -> Leibniz y z -> Leibniz x z
leibnizTrans xy yz px = yz (xy px)

-- | Convert propositional equality '(:~:)' to Leibniz equality.
eqToLeibniz :: forall {a} (x :: a) (y :: a). x :~: y -> Leibniz x y
eqToLeibniz Refl px = px

-- | Convert Leibniz equality to propositional equality '(:~:)'.
leibnizToEq :: forall {a} (x :: a) (y :: a). Leibniz x y -> x :~: y
leibnizToEq f = f @((:~:) x) Refl
