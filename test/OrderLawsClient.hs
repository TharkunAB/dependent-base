{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}

{- | Clients of the comparison laws in "Data.Type.Ord.Dependent.Axioms": the
laws over type variables, a comparator-polymorphic insertion into a sorted
list at 'CmpNat' and 'CmpSymbol', and checks that each axiom forces its
premises.
-}
module OrderLawsClient (checkOrderLaws) where

import Control.Exception (ErrorCall, evaluate, try)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Ord (OrderingI (..))
import Data.Type.Ord.Dependent.Axioms qualified as Ax
import GHC.List (List)
import GHC.Matchability (U)
import GHC.TypeLits (CmpSymbol, SSymbol, Symbol, cmpSymbol, fromSSymbol, symbolSing, withKnownSymbol)
import GHC.TypeNats (CmpNat, SNat, cmpNat, fromSNat, natSing, withKnownNat)
import Numeric.Natural (Natural)
import Prelude

-- The four probes of the issue, as clients of the laws over type variables.

natRefl :: forall (a :: Natural). CmpNat a a :~: EQ
natRefl = Ax.cmpNatRefl @a

natEq :: forall (a :: Natural) (b :: Natural). (CmpNat a b ~ EQ) => a :~: b
natEq = Ax.cmpNatEq @a @b Refl

natFlip :: forall (a :: Natural) (b :: Natural). (CmpNat a b ~ LT) => CmpNat b a :~: GT
natFlip = Ax.cmpNatFlip @a @b Refl

natTrans ::
    forall (a :: Natural) (b :: Natural) (c :: Natural).
    (CmpNat a b ~ LT, CmpNat b c ~ LT) => CmpNat a c :~: LT
natTrans = Ax.cmpNatTrans @a @b @c Refl Refl

symbolRefl :: forall (a :: Symbol). CmpSymbol a a :~: EQ
symbolRefl = Ax.cmpSymbolRefl @a

symbolEq :: forall (a :: Symbol) (b :: Symbol). (CmpSymbol a b ~ EQ) => a :~: b
symbolEq = Ax.cmpSymbolEq @a @b Refl

symbolFlip :: forall (a :: Symbol) (b :: Symbol). (CmpSymbol a b ~ LT) => CmpSymbol b a :~: GT
symbolFlip = Ax.cmpSymbolFlip @a @b Refl

symbolTrans ::
    forall (a :: Symbol) (b :: Symbol) (c :: Symbol).
    (CmpSymbol a b ~ LT, CmpSymbol b c ~ LT) => CmpSymbol a c :~: LT
symbolTrans = Ax.cmpSymbolTrans @a @b @c Refl Refl

-- A comparator-polymorphic insertion. The comparator is a type-level
-- function, so the caller gives a runtime decision for it and its
-- antisymmetry law.

-- | The result of a comparison as runtime evidence.
data OrdW (o :: Ordering) where
    LTW :: OrdW LT
    EQW :: OrdW EQ
    GTW :: OrdW GT

-- | Evidence that a comparison did not give 'GT'.
data NotGT (o :: Ordering) where
    IsLT :: NotGT LT
    IsEQ :: NotGT EQ

-- | A non-empty list of singletons with head @x@, sorted by @cmp@.
data SortedFrom (cmp :: k %U -> k %U -> Ordering) (s :: k -> Type) (x :: k) where
    Last :: s x -> SortedFrom cmp s x
    Next :: s x -> NotGT (cmp x y) -> SortedFrom cmp s y -> SortedFrom cmp s x

-- | The result of inserting @x@ into a sorted list with head @y@.
data Inserted cmp s x y where
    NewHead :: SortedFrom cmp s x -> Inserted cmp s x y
    OldHead :: SortedFrom cmp s y -> Inserted cmp s x y

-- | Insertion keeps a list sorted, for each comparator with antisymmetry.
insertSorted ::
    forall k (cmp :: k %U -> k %U -> Ordering) (s :: k -> Type) (x :: k) (y :: k).
    (forall u v. s u -> s v -> OrdW (cmp u v)) ->
    (forall u v. cmp u v :~: GT -> cmp v u :~: LT) ->
    s x ->
    SortedFrom cmp s y ->
    Inserted cmp s x y
insertSorted decide flipGT sx l = case l of
    Last sy -> case decide sx sy of
        LTW -> NewHead (Next sx IsLT l)
        EQW -> NewHead (Next sx IsEQ l)
        GTW -> case flipGT @x @y Refl of Refl -> OldHead (Next sy IsLT (Last sx))
    Next sy yz rest -> case decide sx sy of
        LTW -> NewHead (Next sx IsLT l)
        EQW -> NewHead (Next sx IsEQ l)
        GTW -> case insertSorted decide (\ @u @v -> flipGT @u @v) sx rest of
            NewHead r -> case flipGT @x @y Refl of Refl -> OldHead (Next sy IsLT r)
            OldHead r -> OldHead (Next sy yz r)

sortedToList :: (forall u. s u -> r) -> SortedFrom cmp s x -> List r
sortedToList f (Last sx) = [f sx]
sortedToList f (Next sx _ rest) = f sx : sortedToList f rest

insertedToList :: (forall u. s u -> r) -> Inserted cmp s x y -> List r
insertedToList f (NewHead l) = sortedToList f l
insertedToList f (OldHead l) = sortedToList f l

decideNat :: SNat a -> SNat b -> OrdW (CmpNat a b)
decideNat a b = withKnownNat a $ withKnownNat b $ case cmpNat a b of
    LTI -> LTW
    EQI -> EQW
    GTI -> GTW

decideSymbol :: SSymbol a -> SSymbol b -> OrdW (CmpSymbol a b)
decideSymbol a b = withKnownSymbol a $ withKnownSymbol b $ case cmpSymbol a b of
    LTI -> LTW
    EQI -> EQW
    GTI -> GTW

insertNat :: Inserted CmpNat SNat 3 1
insertNat =
    insertSorted
        decideNat
        (\ @u @v -> Ax.cmpNatFlip @u @v)
        (natSing @3)
        (Next (natSing @1) IsLT (Last (natSing @5)))

insertSymbol :: Inserted CmpSymbol SSymbol "reader" "error"
insertSymbol =
    insertSorted
        decideSymbol
        (\ @u @v -> Ax.cmpSymbolFlip @u @v)
        (symbolSing @"reader")
        (Next (symbolSing @"error") IsLT (Last (symbolSing @"state")))

-- | Check that evaluating the lemma fails, so that it forced its premise.
forcesPremise :: (a :~: b) -> IO Bool
forcesPremise proof = do
    result <- try (evaluate proof)
    pure $ case result of
        Left (_ :: ErrorCall) -> True
        Right Refl -> False

-- | Run all order law checks.
checkOrderLaws :: IO Bool
checkOrderLaws = do
    forced <-
        sequence
            [ forcesPremise (Ax.cmpNatFlip @3 @2 @GT (error "premise"))
            , forcesPremise (Ax.cmpNatTrans @1 @2 @3 @LT (error "premise") Refl)
            , forcesPremise (Ax.cmpNatTrans @1 @2 @3 @LT Refl (error "premise"))
            , forcesPremise (Ax.cmpSymbolFlip @"b" @"a" @GT (error "premise"))
            , forcesPremise (Ax.cmpSymbolTrans @"a" @"b" @"c" @LT (error "premise") Refl)
            , forcesPremise (Ax.cmpSymbolTrans @"a" @"b" @"c" @LT Refl (error "premise"))
            ]
    pure $
        and forced
            && insertedToList fromSNat insertNat
                == [1, 3, 5]
            && insertedToList fromSSymbol insertSymbol
                == ["error", "reader", "state"]
            && (case (natRefl @7, natEq @7 @7, natFlip @1 @2, natTrans @1 @2 @3) of (Refl, Refl, Refl, Refl) -> True)
            && ( case (symbolRefl @"a", symbolEq @"a" @"a", symbolFlip @"a" @"b", symbolTrans @"a" @"b" @"c") of
                    (Refl, Refl, Refl, Refl) -> True
               )
