{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}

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
    maybeSucc (..),
    shiftVar (..),
    thick (..),
    shiftVarLt,
    shiftVarLtE,
    shiftVarGe,
    shiftVarGeE,
    leShiftVar,
    shiftVarNotEq,
    shiftVarInj,
    shiftVarMonoLe,
    shiftVarMonoLeE,
    shiftVarMonoLt,
    shiftVarMonoLtE,
    shiftVarShiftVar,
    shiftVarShiftVarE,
    thickEq,
    thickLt,
    thickLtE,
    thickGt,
    thickGtE,
    thickShiftVar,
    shiftVarThick,

    -- * Bounded Fin shifting and constructive thickening
    maybeFS (..),
    shiftFinAt (..),
    thickFin (..),
    finToNatShift,
    thickFinEq,
    thickFinShift,
    shiftFinThick,
    ThickFinView (..),
    thickFinView,

    -- * Order-preserving injections (thinnings)
    Thin (..),
    IdThin,
    CofaceThin,
    idThin,
    cofaceThin,
    compThin (..),
    thinFin (..),
    idThinL,
    idThinR,
    compThinAssoc,
    thinFinId,
    thinFinComp,
    thinFinCoface,
) where

import Data.Decision (Dec (..), Not)
import Data.Fin.Dependent (Fin (..), absurdFinZero, finToNat (..))
import Data.List.Dependent (size (..))
import Data.List.Thinning.Dependent.Internal (
    Thin (..),
    compThin (..),
    maybeFS (..),
    maybeSucc (..),
    shiftFinAt (..),
    shiftVar (..),
    thick (..),
    thickFin (..),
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

-- | Erased-index variant of 'shiftVarLt' recursing directly on @LTNat i c@.
shiftVarLtE :: forall {c :: Nat} {i :: Nat}. LTNat i c -> shiftVar c i :~: i
shiftVarLtE (LESucc LEZero) = Refl
shiftVarLtE (LESucc lt@(LESucc _)) = congSucc (shiftVarLtE lt)

-- | At or above cutoff @c@, 'shiftVar' adds one.
shiftVarGe :: foreach (c :: Nat) -> foreach (i :: Nat) -> LE c i -> shiftVar c i :~: Succ i
shiftVarGe Zero _ _ = Refl
shiftVarGe (Succ _) Zero le = case le of {}
shiftVarGe (Succ c) (Succ i) (LESucc le) = congSucc (shiftVarGe c i le)

-- | Erased-index variant of 'shiftVarGe' recursing directly on @LE c i@.
shiftVarGeE :: forall {c :: Nat} {i :: Nat}. LE c i -> shiftVar c i :~: Succ i
shiftVarGeE LEZero = Refl
shiftVarGeE (LESucc le) = congSucc (shiftVarGeE le)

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

-- | Erased-endpoint variant of 'shiftVarMonoLe' requiring only the cutoff @c@.
shiftVarMonoLeE ::
    forall {i :: Nat} {j :: Nat}.
    foreach (c :: Nat) ->
    LE i j ->
    LE (shiftVar c i) (shiftVar c j)
shiftVarMonoLeE Zero le = LESucc le
shiftVarMonoLeE (Succ _) LEZero = LEZero
shiftVarMonoLeE (Succ c) (LESucc le) = LESucc (shiftVarMonoLeE c le)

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

-- | Erased-endpoint variant of 'shiftVarMonoLt' requiring only the cutoff @c@.
shiftVarMonoLtE ::
    forall {i :: Nat} {j :: Nat}.
    foreach (c :: Nat) ->
    LTNat i j ->
    LTNat (shiftVar c i) (shiftVar c j)
shiftVarMonoLtE Zero lt = LESucc lt
shiftVarMonoLtE (Succ _) (LESucc LEZero) = ltZeroSucc
shiftVarMonoLtE (Succ c) (LESucc lt@(LESucc _)) = LESucc (shiftVarMonoLtE c lt)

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

-- | Erased-cutoff variant of 'shiftVarShiftVar' recursing directly on @LE c1 c2@.
shiftVarShiftVarE ::
    forall {c1 :: Nat} {c2 :: Nat}.
    LE c1 c2 ->
    foreach (i :: Nat) ->
    shiftVar (Succ c2) (shiftVar c1 i) :~: shiftVar c1 (shiftVar c2 i)
shiftVarShiftVarE LEZero _ = Refl
shiftVarShiftVarE (LESucc _) Zero = Refl
shiftVarShiftVarE (LESucc le) (Succ i) = congSucc (shiftVarShiftVarE le i)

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

-- | Erased-index variant of 'thickLt' recursing directly on @LTNat i c@.
thickLtE :: forall {c :: Nat} {i :: Nat}. LTNat i c -> thick c i :~: Just i
thickLtE (LESucc LEZero) = Refl
thickLtE (LESucc lt@(LESucc _)) = case thickLtE lt of
    Refl -> Refl

-- | Thickening @Succ i@ when @c <= i@ lowers it to @Just i@.
thickGt :: foreach (c :: Nat) -> foreach (i :: Nat) -> LE c i -> thick c (Succ i) :~: Just i
thickGt Zero _ LEZero = Refl
thickGt (Succ _) Zero le = case le of {}
thickGt (Succ c) (Succ i) (LESucc le) = case thickGt c i le of
    Refl -> Refl

-- | Erased-index variant of 'thickGt' recursing directly on @LE c i@.
thickGtE :: forall {c :: Nat} {i :: Nat}. LE c i -> thick c (Succ i) :~: Just i
thickGtE LEZero = Refl
thickGtE (LESucc le) = case thickGtE le of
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

-- | Thickening a bounded cutoff against itself returns 'Nothing'.
thickFinEq ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    thickFin c c :~: Nothing
thickFinEq FZ = Refl
thickFinEq (FS FZ) = Refl
thickFinEq (FS (FS c)) = case thickFinEq (FS c) of
    Refl -> Refl

-- | Thickening after shifting at the same bounded cutoff cancels identically.
thickFinShift ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin n) ->
    thickFin c (shiftFinAt c i) :~: Just i
thickFinShift FZ _ = Refl
thickFinShift (FS FZ) FZ = Refl
thickFinShift (FS (FS _)) FZ = Refl
thickFinShift (FS FZ) (FS i) = case thickFinShift FZ i of
    Refl -> Refl
thickFinShift (FS (FS c)) (FS i) = case thickFinShift (FS c) i of
    Refl -> Refl

-- | Shifting after a successful bounded thickening recovers the original position.
shiftFinThick ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin (Succ n)) ->
    foreach (j :: Fin n) ->
    thickFin c i :~: Just j ->
    shiftFinAt c j :~: i
shiftFinThick c i _ eq = case thickFinView c i of
    ThickEq -> case thickFinEq c of
        Refl -> case eq of {}
    ThickNeq j' eqShift -> case eqShift of
        Refl -> case thickFinShift c j' of
            Refl -> case eq of
                Refl -> Refl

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

-- | Type-level identity thinning on @Fin n@.
type IdThin :: forall (n :: Nat) -> Thin n n
type family IdThin n where
    IdThin Zero = TNil
    IdThin (Succ n) = TKeep (IdThin n)

-- | Type-level elementary coface thinning omitting position @c@ from @Fin (Succ n)@.
type CofaceThin :: forall (n :: Nat) -> Fin (Succ n) -> Thin n (Succ n)
type family CofaceThin n c where
    CofaceThin Zero FZ = TDrop TNil
    CofaceThin (Succ m) FZ = TDrop (TKeep (IdThin m))
    CofaceThin (Succ m) (FS c) = TKeep (CofaceThin m c)

-- | Runtime identity order-preserving injection on @Fin n@.
idThin :: foreach (n :: Nat) -> Thin n n
idThin Zero = TNil
idThin (Succ n) = TKeep (idThin n)

-- | Runtime elementary coface thinning omitting position @c@ from @Fin (Succ n)@.
cofaceThin :: foreach (n :: Nat) -> Fin (Succ n) -> Thin n (Succ n)
cofaceThin Zero FZ = TDrop TNil
cofaceThin (Succ m) FZ = TDrop (TKeep (idThin m))
cofaceThin Zero (FS c') = case c' of {}
cofaceThin (Succ m) (FS c') = TKeep (cofaceThin m c')

-- | Left identity law for thinning composition: @compThin (IdThin n) th == th@.
idThinL ::
    forall {m :: Nat} {n :: Nat}.
    foreach (th :: Thin m n) ->
    compThin (IdThin n) th :~: th
idThinL TNil = Refl
idThinL (TKeep th) = cong TKeep (idThinL th)
idThinL (TDrop th) = cong TDrop (idThinL th)

-- | Right identity law for thinning composition: @compThin th (IdThin m) == th@.
idThinR ::
    forall {m :: Nat} {n :: Nat}.
    foreach (th :: Thin m n) ->
    compThin th (IdThin m) :~: th
idThinR TNil = Refl
idThinR (TKeep th) = cong TKeep (idThinR th)
idThinR (TDrop th) = cong TDrop (idThinR th)

-- | Associativity law for thinning composition in Delta_+.
compThinAssoc ::
    forall {j :: Nat} {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (th1 :: Thin m n) ->
    foreach (th2 :: Thin k m) ->
    foreach (th3 :: Thin j k) ->
    compThin (compThin th1 th2) th3 :~: compThin th1 (compThin th2 th3)
compThinAssoc TNil TNil TNil = Refl
compThinAssoc (TDrop th1) th2 th3 = cong TDrop (compThinAssoc th1 th2 th3)
compThinAssoc (TKeep th1) (TDrop th2) th3 = cong TDrop (compThinAssoc th1 th2 th3)
compThinAssoc (TKeep th1) (TKeep th2) (TDrop th3) = cong TDrop (compThinAssoc th1 th2 th3)
compThinAssoc (TKeep th1) (TKeep th2) (TKeep th3) = cong TKeep (compThinAssoc th1 th2 th3)

-- | Applying the identity thinning leaves every bounded position unchanged.
thinFinId ::
    forall {n :: Nat}.
    foreach (i :: Fin n) ->
    thinFin (IdThin n) i :~: i
thinFinId FZ = Refl
thinFinId (FS i) = cong FS (thinFinId i)

-- | Functoriality of 'thinFin': applying a composite thinning equals composing applications.
thinFinComp ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (th1 :: Thin m n) ->
    foreach (th2 :: Thin k m) ->
    foreach (i :: Fin k) ->
    thinFin (compThin th1 th2) i :~: thinFin th1 (thinFin th2 i)
thinFinComp TNil TNil i = absurdFinZero i
thinFinComp (TDrop th1) th2 i = cong FS (thinFinComp th1 th2 i)
thinFinComp (TKeep th1) (TDrop th2) i = cong FS (thinFinComp th1 th2 i)
thinFinComp (TKeep _) (TKeep _) FZ = Refl
thinFinComp (TKeep th1) (TKeep th2) (FS i) = cong FS (thinFinComp th1 th2 i)

-- | Applying 'CofaceThin' to a bounded position agrees with 'shiftFinAt'.
thinFinCoface ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin n) ->
    thinFin (CofaceThin n c) i :~: shiftFinAt c i
thinFinCoface FZ FZ = Refl
thinFinCoface FZ (FS i) = cong FS (cong FS (thinFinId i))
thinFinCoface (FS _) FZ = Refl
thinFinCoface (FS c) (FS i) = cong FS (thinFinCoface c i)
