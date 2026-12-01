{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Indexed list membership ('Lookup'), structural length ('Len'), indexed
insertion ('Insert'), de Bruijn / simplicial coface shifting ('shiftVar') and
thickening ('thick'), bounded 'Fin' shifting ('shiftFinAt') and constructive
McBride thickening ('ThickFinView', 'thickFinView', 'thickFin'), and
order-preserving injections ('Thin').
-}
module Data.List.Thinning.Dependent (
    -- * Indexed list membership, length, and insertion
    Lookup (..),
    LookupAt (..),
    lookupUnique,
    lookupDec,
    Len (..),
    lenUnique,
    lengthToLen,
    lenEqLength,
    lookupLtLen,
    Insert (..),
    insertLen,
    insertLookupHere,
    insertLookupShift,
    insertLookupThick,

    -- * Natural-number shifting and thickening algebra
    shiftVar (..),
    thick (..),
    shiftVarLt,
    shiftVarGe,
    leShiftVar,
    shiftVarNotEq,
    shiftVarInj,
    shiftVarMonoLe,
    shiftVarMonoLt,
    shiftVarShiftVar,
    thickEq,
    thickLt,
    thickGt,
    thickShiftVar,
    shiftVarThick,

    -- * Bounded Fin shifting and constructive thickening
    shiftFinAt (..),
    thickFin,
    finToNatShift,
    ThickFinView (..),
    thickFinView,

    -- * Order-preserving injections (thinnings)
    Thin (..),
    idThin,
    cofaceThin,
    compThin (..),
    thinFin (..),
) where

import Data.Decision (Dec (..), Not)
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.List.Dependent (size (..))
import Data.List.Thinning.Dependent.Internal (
    Thin (..),
    compThin (..),
    shiftFinAt (..),
    shiftVar (..),
    thick (..),
    thickFin,
    thinFin (..),
 )
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Dependent.Properties (congSucc, succInjective)
import Data.Nat.Order.Dependent (leRefl, leSuccR, ltZeroSucc)
import Data.Type.Equality.Dependent (cong, (:~:) (Refl))
import Prelude (Maybe (..))

-- | Proof that element @x@ occurs at zero-based index @i@ in list @xs@.
data Lookup (xs :: [a]) (i :: Nat) (x :: a) where
    LookupHere :: forall {a} {x :: a} {xs :: [a]}. Lookup (x : xs) Zero x
    LookupThere ::
        forall {a} {y :: a} {xs :: [a]} {i :: Nat} {x :: a}.
        Lookup xs i x ->
        Lookup (y : xs) (Succ i) x

-- | Existential witness that some element exists at index @i@ in list @xs@.
data LookupAt (xs :: [a]) (i :: Nat) where
    MkLookupAt :: forall {a} {xs :: [a]} {i :: Nat} {x :: a}. Lookup xs i x -> LookupAt xs i

-- | List lookup at a given index determines the element uniquely.
lookupUnique ::
    forall {a} {xs :: [a]} {i :: Nat} {x :: a} {y :: a}.
    Lookup xs i x ->
    Lookup xs i y ->
    x :~: y
lookupUnique LookupHere LookupHere = Refl
lookupUnique (LookupThere p) (LookupThere q) = lookupUnique p q

-- | Decide whether list @xs@ has an element at index @i@.
lookupDec :: forall {a}. foreach (xs :: [a]) -> foreach (i :: Nat) -> Dec (LookupAt xs i)
lookupDec [] _ = No (\case MkLookupAt p -> case p of {})
lookupDec (_ : _) Zero = Yes (MkLookupAt LookupHere)
lookupDec (_ : xs) (Succ i) = case lookupDec xs i of
    Yes (MkLookupAt p) -> Yes (MkLookupAt (LookupThere p))
    No contra -> No (\case MkLookupAt (LookupThere p) -> contra (MkLookupAt p))

-- | Structural proof that list @xs@ has length @k@.
data Len (xs :: [a]) (k :: Nat) where
    LenNil :: forall {a}. Len ('[] :: [a]) Zero
    LenCons :: forall {a} {x :: a} {xs :: [a]} {k :: Nat}. Len xs k -> Len (x : xs) (Succ k)

-- | A list has a unique structural length.
lenUnique :: forall {a} {xs :: [a]} {m :: Nat} {n :: Nat}. Len xs m -> Len xs n -> m :~: n
lenUnique LenNil LenNil = Refl
lenUnique (LenCons p) (LenCons q) = congSucc (lenUnique p q)

-- | Construct a structural length proof matching 'size'.
lengthToLen :: forall {a}. foreach (xs :: [a]) -> Len xs (size xs)
lengthToLen [] = LenNil
lengthToLen (_ : xs) = LenCons (lengthToLen xs)

-- | Structural length agrees with the certified 'size' function.
lenEqLength :: forall {a} {xs :: [a]} {k :: Nat}. Len xs k -> size xs :~: k
lenEqLength LenNil = Refl
lenEqLength (LenCons p) = congSucc (lenEqLength p)

-- | Any valid lookup index is strictly below the list's length.
lookupLtLen :: forall {a} {xs :: [a]} {i :: Nat} {x :: a} {k :: Nat}. Lookup xs i x -> Len xs k -> LTNat i k
lookupLtLen LookupHere (LenCons _) = ltZeroSucc
lookupLtLen (LookupThere p) (LenCons l) = LESucc (lookupLtLen p l)

-- | Proof that inserting element @x@ into @xs@ at index @i@ yields @ys@.
data Insert (xs :: [a]) (i :: Nat) (x :: a) (ys :: [a]) where
    InsertHere :: forall {a} {xs :: [a]} {x :: a}. Insert xs Zero x (x : xs)
    InsertThere ::
        forall {a} {y :: a} {xs :: [a]} {i :: Nat} {x :: a} {ys :: [a]}.
        Insert xs i x ys ->
        Insert (y : xs) (Succ i) x (y : ys)

-- | Inserting an element increments the list's length by one.
insertLen ::
    forall {a} {xs :: [a]} {i :: Nat} {x :: a} {ys :: [a]} {k :: Nat}.
    Insert xs i x ys ->
    Len xs k ->
    Len ys (Succ k)
insertLen InsertHere l = LenCons l
insertLen (InsertThere ins) (LenCons l) = LenCons (insertLen ins l)

-- | Looking up the insertion position recovers the inserted element.
insertLookupHere ::
    forall {a} {xs :: [a]} {i :: Nat} {x :: a} {ys :: [a]}.
    Insert xs i x ys ->
    Lookup ys i x
insertLookupHere InsertHere = LookupHere
insertLookupHere (InsertThere ins) = LookupThere (insertLookupHere ins)

-- | Shifting an existing index past an insertion preserves the looked-up element.
insertLookupShift ::
    forall {a} {xs :: [a]} {c :: Nat} {y :: a} {ys :: [a]} {i :: Nat} {x :: a}.
    Insert xs c y ys ->
    Lookup xs i x ->
    Lookup ys (shiftVar c i) x
insertLookupShift InsertHere p = LookupThere p
insertLookupShift (InsertThere _) LookupHere = LookupHere
insertLookupShift (InsertThere ins) (LookupThere p) = LookupThere (insertLookupShift ins p)

-- | Thickening an index after an insertion recovers its pre-insertion lookup.
insertLookupThick ::
    forall {a} {xs :: [a]} {y :: a} {ys :: [a]} {x :: a}.
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    Insert xs c y ys ->
    Lookup ys i x ->
    thick c i :~: Just j ->
    Lookup xs j x
insertLookupThick Zero Zero _ InsertHere LookupHere eq = case eq of {}
insertLookupThick Zero (Succ _) _ InsertHere (LookupThere p) Refl = p
insertLookupThick (Succ _) Zero _ (InsertThere _) LookupHere Refl = LookupHere
insertLookupThick (Succ c) (Succ i) _ (InsertThere ins) (LookupThere p) eq =
    case thick c i of
        Nothing -> case eq of {}
        Just j' -> case eq of
            Refl -> LookupThere (insertLookupThick c i j' ins p Refl)

-- | Below cutoff @c@, 'shiftVar' is the identity.
shiftVarLt :: foreach (c :: Nat) -> foreach (i :: Nat) -> LTNat i c -> shiftVar c i :~: i
shiftVarLt Zero _ lt = case lt of {}
shiftVarLt (Succ _) Zero _ = Refl
shiftVarLt (Succ c) (Succ i) (LESucc lt) = congSucc (shiftVarLt c i lt)

-- | At or above cutoff @c@, 'shiftVar' adds one.
shiftVarGe :: foreach (c :: Nat) -> foreach (i :: Nat) -> LE c i -> shiftVar c i :~: Succ i
shiftVarGe Zero _ _ = Refl
shiftVarGe (Succ _) Zero le = case le of {}
shiftVarGe (Succ c) (Succ i) (LESucc le) = congSucc (shiftVarGe c i le)

-- | Shifting never decreases an index.
leShiftVar :: foreach (c :: Nat) -> foreach (i :: Nat) -> LE i (shiftVar c i)
leShiftVar Zero i = leSuccR (leRefl i)
leShiftVar (Succ _) Zero = LEZero
leShiftVar (Succ c) (Succ i) = LESucc (leShiftVar c i)

-- | The cutoff @c@ never lies in the image of @shiftVar c@.
shiftVarNotEq :: foreach (c :: Nat) -> foreach (i :: Nat) -> Not (shiftVar c i :~: c)
shiftVarNotEq Zero _ eq = case eq of {}
shiftVarNotEq (Succ _) Zero eq = case eq of {}
shiftVarNotEq (Succ c) (Succ i) eq = shiftVarNotEq c i (succInjective eq)

-- | 'shiftVar' is injective at every cutoff.
shiftVarInj ::
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    shiftVar c i :~: shiftVar c j ->
    i :~: j
shiftVarInj Zero _ _ eq = succInjective eq
shiftVarInj (Succ _) Zero Zero _ = Refl
shiftVarInj (Succ _) Zero (Succ _) eq = case eq of {}
shiftVarInj (Succ _) (Succ _) Zero eq = case eq of {}
shiftVarInj (Succ c) (Succ i) (Succ j) eq = congSucc (shiftVarInj c i j (succInjective eq))

-- | 'shiftVar' is monotone with respect to 'LE'.
shiftVarMonoLe ::
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    LE i j ->
    LE (shiftVar c i) (shiftVar c j)
shiftVarMonoLe Zero _ _ le = LESucc le
shiftVarMonoLe (Succ _) Zero Zero LEZero = LEZero
shiftVarMonoLe (Succ _) Zero (Succ _) LEZero = LEZero
shiftVarMonoLe (Succ c) (Succ i) (Succ j) (LESucc le) = LESucc (shiftVarMonoLe c i j le)

-- | 'shiftVar' is strictly monotone with respect to 'LTNat'.
shiftVarMonoLt ::
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    LTNat i j ->
    LTNat (shiftVar c i) (shiftVar c j)
shiftVarMonoLt Zero _ _ lt = LESucc lt
shiftVarMonoLt (Succ _) Zero Zero lt = case lt of {}
shiftVarMonoLt (Succ _) Zero (Succ _) _ = ltZeroSucc
shiftVarMonoLt (Succ c) (Succ i) (Succ j) (LESucc lt) = LESucc (shiftVarMonoLt c i j lt)

{- | Simplicial coface identity: for @c1 <= c2@, shifting at @c1@ and then at
@Succ c2@ equals shifting at @c2@ and then at @c1@.
-}
shiftVarShiftVar ::
    foreach (c1 :: Nat) ->
    foreach (c2 :: Nat) ->
    foreach (i :: Nat) ->
    LE c1 c2 ->
    shiftVar (Succ c2) (shiftVar c1 i) :~: shiftVar c1 (shiftVar c2 i)
shiftVarShiftVar Zero _ _ LEZero = Refl
shiftVarShiftVar (Succ _) Zero _ le = case le of {}
shiftVarShiftVar (Succ _) (Succ _) Zero (LESucc _) = Refl
shiftVarShiftVar (Succ c1) (Succ c2) (Succ i) (LESucc le) =
    congSucc (shiftVarShiftVar c1 c2 i le)

-- | Thickening a cutoff against itself returns 'Nothing'.
thickEq :: foreach (c :: Nat) -> thick c c :~: Nothing
thickEq Zero = Refl
thickEq (Succ c) = case thickEq c of
    Refl -> Refl

-- | Thickening an index strictly below @c@ leaves it unchanged.
thickLt :: foreach (c :: Nat) -> foreach (i :: Nat) -> LTNat i c -> thick c i :~: Just i
thickLt Zero _ lt = case lt of {}
thickLt (Succ _) Zero _ = Refl
thickLt (Succ c) (Succ i) (LESucc lt) = case thickLt c i lt of
    Refl -> Refl

-- | Thickening @Succ i@ when @c <= i@ lowers it to @Just i@.
thickGt :: foreach (c :: Nat) -> foreach (i :: Nat) -> LE c i -> thick c (Succ i) :~: Just i
thickGt Zero _ LEZero = Refl
thickGt (Succ _) Zero le = case le of {}
thickGt (Succ c) (Succ i) (LESucc le) = case thickGt c i le of
    Refl -> Refl

-- | Thickening after shifting at the same cutoff cancels identically.
thickShiftVar :: foreach (c :: Nat) -> foreach (i :: Nat) -> thick c (shiftVar c i) :~: Just i
thickShiftVar Zero _ = Refl
thickShiftVar (Succ _) Zero = Refl
thickShiftVar (Succ c) (Succ i) = case thickShiftVar c i of
    Refl -> Refl

-- | Shifting after a successful thickening recovers the original index.
shiftVarThick ::
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    thick c i :~: Just j ->
    shiftVar c j :~: i
shiftVarThick Zero Zero _ eq = case eq of {}
shiftVarThick Zero (Succ _) _ Refl = Refl
shiftVarThick (Succ _) Zero _ Refl = Refl
shiftVarThick (Succ c) (Succ i) _ eq =
    case thick c i of
        Nothing -> case eq of {}
        Just j' -> case eq of
            Refl -> congSucc (shiftVarThick c i j' Refl)

-- | Bounded coface shifting agrees with 'shiftVar' after forgetting bounds via 'finToNat'.
finToNatShift ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin n) ->
    finToNat (shiftFinAt c i) :~: shiftVar (finToNat c) (finToNat i)
finToNatShift FZ _ = Refl
finToNatShift (FS _) FZ = Refl
finToNatShift (FS c) (FS i) = congSucc (finToNatShift c i)

{- | Constructive McBride thickening view: comparing two positions in
@Fin (Succ n)@ either identifies them ('ThickEq') or exhibits a lower position
@j :: Fin n@ whose image under @shiftFinAt c@ equals @i@.
-}
data ThickFinView (c :: Fin (Succ n)) (i :: Fin (Succ n)) where
    ThickEq :: forall {n :: Nat} {c :: Fin (Succ n)}. ThickFinView c c
    ThickNeq ::
        forall {n :: Nat} {c :: Fin (Succ n)} {i :: Fin (Succ n)}.
        foreach (j :: Fin n) ->
        shiftFinAt c j :~: i ->
        ThickFinView c i

-- | Constructively thicken position @i@ away from cutoff @c@ in @Fin (Succ n)@.
thickFinView ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin (Succ n)) ->
    ThickFinView c i
thickFinView FZ FZ = ThickEq
thickFinView FZ (FS i) = ThickNeq i Refl
thickFinView (FS FZ) FZ = ThickNeq FZ Refl
thickFinView (FS (FS _)) FZ = ThickNeq FZ Refl
thickFinView (FS FZ) (FS i) = case thickFinView FZ i of
    ThickEq -> ThickEq
    ThickNeq j eq -> ThickNeq (FS j) (cong FS eq)
thickFinView (FS (FS c)) (FS i) = case thickFinView (FS c) i of
    ThickEq -> ThickEq
    ThickNeq j eq -> ThickNeq (FS j) (cong FS eq)

-- | Identity order-preserving injection on @Fin n@.
idThin :: foreach (n :: Nat) -> Thin n n
idThin Zero = TNil
idThin (Succ n) = TKeep (idThin n)

-- | Elementary coface thinning omitting position @c@ from @Fin (Succ n)@.
cofaceThin :: foreach (n :: Nat) -> Fin (Succ n) -> Thin n (Succ n)
cofaceThin n c = case c of
    FZ -> TDrop (idThin n)
    FS c' -> case n of
        Zero -> case c' of {}
        Succ m -> TKeep (cofaceThin m c')
