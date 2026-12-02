{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | 'Thin'-indexed environments ('selectVec') and scoped simultaneous
substitutions ('Sub'), together with contravariant thinning laws, generic
substitution combinators ('tabulateSub', 'idSub', 'weakenSub', 'liftSub',
'singleSub', 'compSub'), and full categorical renaming/substitution laws on
'Fin' and 'Thin'.
-}
module Data.List.Env.Dependent (
    -- * Thinning-indexed vector environments
    selectVec (..),
    selectVecId,
    selectVecComp,
    lookupSelectVec,
    selectVecMap,

    -- * Scoped simultaneous substitutions
    Sub (..),
    lookupSub (..),
    selectSub (..),
    mapSub (..),
    tabulateSub,
    thinToSub,
    idSub,
    weakenSub,
    liftSub,
    singleSub,
    compSub,

    -- * Substitution thinning and mapping laws
    selectSubId,
    selectSubComp,
    lookupSelectSub,
    lookupMapSub,
    mapSubSelect,

    -- * Certified variable-renaming substitutions
    shiftFinSub (..),
    renToSub (..),
    compFinSub (..),
    idFinSub,
    liftFinSub,
    singleFinSub,
    idThinReveal,
    lookupShiftFinSub,
    lookupRenToSub,
    lookupIdFinSub,
    lookupCompFinSub,
    compFinSubShiftL,
    compFinSubShiftR,
    idFinSubL,
    idFinSubR,
    compFinSubAssoc,
    renToSubComp,
) where

import Data.Fin.Dependent (Fin (..), absurdFinZero)
import Data.Kind (Type)
import Data.List.Env.Dependent.Internal (
    Sub (..),
    compFinSub (..),
    lookupSub (..),
    mapSub (..),
    renToSub (..),
    selectSub (..),
    selectVec (..),
    shiftFinSub (..),
 )
import Data.List.Thinning.Dependent (IdThin, Thin (..), compThin (..), idThin, thinFin (..), thinFinId)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (Inspect (..), cong, cong2, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..), lookupVec (..), mapVec (..))
import Prelude ()

{- Note [Thin-indexed environments and simultaneous substitutions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Order-preserving injections ('Thin') act contravariantly on length-indexed
environments ('Vec a n') via 'selectVec' and on simultaneous substitutions
('Sub t m n') via 'selectSub'. Both satisfy identity, composition, and
'lookupVec'/'lookupSub' preservation laws ('lookupSelectVec', 'lookupSelectSub').

For variable substitutions @Sub Fin m n@, 'renToSub' embeds the simplex
category @Thin@ faithfully into @Sub Fin@: 'lookupRenToSub' proves that
looking up @i@ in @renToSub th@ equals @thinFin th i@, 'renToSubComp' proves
that 'renToSub' preserves composition, and 'idFinSubL'/'idFinSubR'/
'compFinSubAssoc' establish the category laws for 'compFinSub'.
-}

-- | Thinning a vector by 'IdThin' is the identity.
selectVecId ::
    forall {a} {n :: Nat}.
    foreach (v :: Vec a n) ->
    selectVec (IdThin n) v :~: v
selectVecId VNil = Refl
selectVecId (VCons x xs) = cong (VCons x) (selectVecId xs)

-- | Contravariant functoriality of 'selectVec' under thinning composition.
selectVecComp ::
    forall {a} {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (th1 :: Thin m n) ->
    foreach (th2 :: Thin k m) ->
    foreach (v :: Vec a n) ->
    selectVec (compThin th1 th2) v :~: selectVec th2 (selectVec th1 v)
selectVecComp th1 th2 v = case th1 of
    TNil -> case th2 of
        TNil -> case v of
            VNil -> Refl
    TDrop th1' -> case v of
        VCons _ xs -> selectVecComp th1' th2 xs
    TKeep th1' -> case th2 of
        TDrop th2' -> case v of
            VCons _ xs -> selectVecComp th1' th2' xs
        TKeep th2' -> case v of
            VCons x xs -> cong (VCons x) (selectVecComp th1' th2' xs)

-- | Looking up @i@ in a thinned vector equals looking up @thinFin th i@ in the original vector.
lookupSelectVec ::
    forall {a} {m :: Nat} {n :: Nat}.
    foreach (th :: Thin m n) ->
    foreach (i :: Fin m) ->
    foreach (v :: Vec a n) ->
    lookupVec i (selectVec th v) :~: lookupVec (thinFin th i) v
lookupSelectVec th i v = case th of
    TNil -> absurdFinZero i
    TDrop th' -> case v of
        VCons _ xs -> lookupSelectVec th' i xs
    TKeep th' -> case v of
        VCons _ xs -> case i of
            FZ -> Refl
            FS i' -> lookupSelectVec th' i' xs

-- | Naturality of 'selectVec' with respect to 'mapVec'.
selectVecMap ::
    forall {a} {b} {m :: Nat} {n :: Nat}.
    foreach (f :: a -> b) ->
    foreach (th :: Thin m n) ->
    foreach (v :: Vec a n) ->
    selectVec th (mapVec f v) :~: mapVec f (selectVec th v)
selectVecMap f th v = case th of
    TNil -> case v of
        VNil -> Refl
    TDrop th' -> case v of
        VCons _ xs -> selectVecMap f th' xs
    TKeep th' -> case v of
        VCons _ xs -> cong2 VCons Refl (selectVecMap f th' xs)

-- | Build a substitution @Sub t m n@ by tabulating @f :: Fin m -> t n@.
tabulateSub ::
    forall {t :: Nat -> Type} {n :: Nat}.
    foreach (m :: Nat) ->
    (Fin m -> t n) ->
    Sub t m n
tabulateSub Zero _ = SNil
tabulateSub (Succ m') f = SCons (f FZ) (tabulateSub m' (\i -> f (FS i)))

-- | Lift an order-preserving thinning @Thin m n@ into a term substitution using variable embedding @var@.
thinToSub ::
    forall {t :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (forall {k :: Nat}. Fin k -> t k) ->
    Thin m n ->
    Sub t m n
thinToSub var th = mapSub var (renToSub th)

-- | Build the identity substitution on scope @n@ from variable embedding @var@.
idSub ::
    forall {t :: Nat -> Type}.
    (forall {k :: Nat}. Fin k -> t k) ->
    foreach (n :: Nat) ->
    Sub t n n
idSub var n = thinToSub var (idThin n)

-- | Weaken every target term in a substitution by one scope.
weakenSub ::
    forall {t :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (t n -> t (Succ n)) ->
    Sub t m n ->
    Sub t m (Succ n)
weakenSub = mapSub

-- | Lift a substitution under a binder, mapping @FZ@ to @var FZ@ and weakening existing entries.
liftSub ::
    forall {t :: Nat -> Type} {m :: Nat} {n :: Nat}.
    t (Succ n) ->
    (t n -> t (Succ n)) ->
    Sub t m n ->
    Sub t (Succ m) (Succ n)
liftSub v0 wk sub = SCons v0 (weakenSub wk sub)

-- | Single-variable substitution mapping @FZ@ to @u@ and every @FS i@ to @var i@.
singleSub ::
    forall {t :: Nat -> Type}.
    (forall {k :: Nat}. Fin k -> t k) ->
    foreach (n :: Nat) ->
    t n ->
    Sub t (Succ n) n
singleSub var n u = SCons u (idSub var n)

-- | Compose two simultaneous substitutions using a term substitution action @subst@.
compSub ::
    forall {t :: Nat -> Type} {k :: Nat} {m :: Nat} {n :: Nat}.
    (Sub t m n -> t m -> t n) ->
    Sub t m n ->
    Sub t k m ->
    Sub t k n
compSub subst sub1 = mapSub (subst sub1)

-- | Pre-composing a substitution with 'IdThin' is the identity.
selectSubId ::
    forall {t :: Nat -> Type} {m :: Nat} {n :: Nat}.
    foreach (sub :: Sub t m n) ->
    selectSub (IdThin m) sub :~: sub
selectSubId SNil = Refl
selectSubId (SCons x rest) = cong (SCons x) (selectSubId rest)

-- | Contravariant functoriality of 'selectSub' under thinning composition.
selectSubComp ::
    forall {t :: Nat -> Type} {j :: Nat} {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (th1 :: Thin k m) ->
    foreach (th2 :: Thin j k) ->
    foreach (sub :: Sub t m n) ->
    selectSub (compThin th1 th2) sub :~: selectSub th2 (selectSub th1 sub)
selectSubComp th1 th2 sub = case th1 of
    TNil -> case th2 of
        TNil -> case sub of
            SNil -> Refl
    TDrop th1' -> case sub of
        SCons _ rest -> selectSubComp th1' th2 rest
    TKeep th1' -> case th2 of
        TDrop th2' -> case sub of
            SCons _ rest -> selectSubComp th1' th2' rest
        TKeep th2' -> case sub of
            SCons x rest -> cong (SCons x) (selectSubComp th1' th2' rest)

-- | Looking up @i@ in a thinned substitution equals looking up @thinFin th i@ in the original substitution.
lookupSelectSub ::
    forall {t :: Nat -> Type} {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (th :: Thin k m) ->
    foreach (i :: Fin k) ->
    foreach (sub :: Sub t m n) ->
    lookupSub i (selectSub th sub) :~: lookupSub (thinFin th i) sub
lookupSelectSub th i sub = case th of
    TNil -> absurdFinZero i
    TDrop th' -> case sub of
        SCons _ rest -> lookupSelectSub th' i rest
    TKeep th' -> case sub of
        SCons _ rest -> case i of
            FZ -> Refl
            FS i' -> lookupSelectSub th' i' rest

-- | 'mapSub' commutes with 'lookupSub'.
lookupMapSub ::
    forall {t :: Nat -> Type} {u :: Nat -> Type} {m :: Nat} {n :: Nat} {k :: Nat}.
    foreach (f :: t n -> u k) ->
    foreach (i :: Fin m) ->
    foreach (sub :: Sub t m n) ->
    lookupSub i (mapSub f sub) :~: f (lookupSub i sub)
lookupMapSub f i sub = case sub of
    SNil -> absurdFinZero i
    SCons _ rest -> case i of
        FZ -> Refl
        FS i' -> lookupMapSub f i' rest

-- | Naturality of 'selectSub' with respect to 'mapSub'.
mapSubSelect ::
    forall {t :: Nat -> Type} {u :: Nat -> Type} {j :: Nat} {m :: Nat} {n :: Nat} {k :: Nat}.
    foreach (f :: t n -> u k) ->
    foreach (th :: Thin j m) ->
    foreach (sub :: Sub t m n) ->
    selectSub th (mapSub f sub) :~: mapSub f (selectSub th sub)
mapSubSelect f th sub = case th of
    TNil -> case sub of
        SNil -> Refl
    TDrop th' -> case sub of
        SCons _ rest -> mapSubSelect f th' rest
    TKeep th' -> case sub of
        SCons _ rest -> cong2 SCons Refl (mapSubSelect f th' rest)

-- | Runtime identity variable substitution on scope @n@.
idFinSub :: foreach (n :: Nat) -> Sub Fin n n
idFinSub n = renToSub (idThin n)

-- | Lift a variable substitution under a binder.
liftFinSub :: forall {m :: Nat} {n :: Nat}. Sub Fin m n -> Sub Fin (Succ m) (Succ n)
liftFinSub sub = SCons FZ (shiftFinSub sub)

-- | Single-variable substitution on 'Fin' mapping @FZ@ to @u@ and @FS i@ to @i@.
singleFinSub :: foreach (n :: Nat) -> Fin n -> Sub Fin (Succ n) n
singleFinSub n u = SCons u (idFinSub n)

-- | Produce a runtime thinning equal to the type-level identity thinning 'IdThin'.
idThinReveal :: foreach (n :: Nat) -> Inspect (IdThin n)
idThinReveal Zero = Reveal TNil Refl
idThinReveal (Succ n) = case idThinReveal n of
    Reveal th Refl -> Reveal (TKeep th) Refl

-- | Looking up @i@ in a shifted 'Fin' substitution shifts the looked-up variable by 'FS'.
lookupShiftFinSub ::
    forall {m :: Nat} {n :: Nat}.
    foreach (i :: Fin m) ->
    foreach (sub :: Sub Fin m n) ->
    lookupSub i (shiftFinSub sub) :~: FS (lookupSub i sub)
lookupShiftFinSub FZ (SCons _ _) = Refl
lookupShiftFinSub (FS i) (SCons _ rest) = lookupShiftFinSub i rest

-- | Looking up @i@ in @renToSub th@ agrees with @thinFin th i@.
lookupRenToSub ::
    forall {m :: Nat} {n :: Nat}.
    foreach (th :: Thin m n) ->
    foreach (i :: Fin m) ->
    lookupSub i (renToSub th) :~: thinFin th i
lookupRenToSub TNil i = absurdFinZero i
lookupRenToSub (TDrop th) i =
    trans (lookupShiftFinSub i (renToSub th)) (cong FS (lookupRenToSub th i))
lookupRenToSub (TKeep _) FZ = Refl
lookupRenToSub (TKeep th) (FS i) =
    trans (lookupShiftFinSub i (renToSub th)) (cong FS (lookupRenToSub th i))

-- | Looking up @i@ in the identity variable substitution returns @i@.
lookupIdFinSub ::
    foreach (n :: Nat) ->
    foreach (i :: Fin n) ->
    lookupSub i (renToSub (IdThin n)) :~: i
lookupIdFinSub n i = case idThinReveal n of
    Reveal th Refl -> trans (lookupRenToSub th i) (thinFinId i)

-- | Looking up @i@ in a composite variable substitution equals composing lookups.
lookupCompFinSub ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (sub1 :: Sub Fin m n) ->
    foreach (sub2 :: Sub Fin k m) ->
    foreach (i :: Fin k) ->
    lookupSub i (compFinSub sub1 sub2) :~: lookupSub (lookupSub i sub2) sub1
lookupCompFinSub _ (SCons _ _) FZ = Refl
lookupCompFinSub sub1 (SCons _ rest) (FS i) = lookupCompFinSub sub1 rest i

-- | Shifting the outer substitution commutes with 'compFinSub'.
compFinSubShiftL ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (sub1 :: Sub Fin m n) ->
    foreach (sub2 :: Sub Fin k m) ->
    compFinSub (shiftFinSub sub1) sub2 :~: shiftFinSub (compFinSub sub1 sub2)
compFinSubShiftL _ SNil = Refl
compFinSubShiftL sub1 (SCons i rest) =
    cong2 SCons (lookupShiftFinSub i sub1) (compFinSubShiftL sub1 rest)

-- | Shifting the inner substitution drops the head entry of the outer substitution.
compFinSubShiftR ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (x :: Fin n) ->
    foreach (sub1 :: Sub Fin m n) ->
    foreach (sub2 :: Sub Fin k m) ->
    compFinSub (SCons x sub1) (shiftFinSub sub2) :~: compFinSub sub1 sub2
compFinSubShiftR _ _ SNil = Refl
compFinSubShiftR x sub1 (SCons _ rest) =
    cong2 SCons Refl (compFinSubShiftR x sub1 rest)

-- | Left identity law for variable-substitution composition.
idFinSubL ::
    forall {m :: Nat}.
    foreach (n :: Nat) ->
    foreach (sub :: Sub Fin m n) ->
    compFinSub (renToSub (IdThin n)) sub :~: sub
idFinSubL _ SNil = Refl
idFinSubL n (SCons i rest) =
    cong2 SCons (lookupIdFinSub n i) (idFinSubL n rest)

-- | Right identity law for variable-substitution composition.
idFinSubR ::
    forall {n :: Nat}.
    foreach (m :: Nat) ->
    foreach (sub :: Sub Fin m n) ->
    compFinSub sub (renToSub (IdThin m)) :~: sub
idFinSubR m sub = case m of
    Zero -> case sub of
        SNil -> Refl
    Succ m' -> case sub of
        SCons x rest ->
            case idThinReveal m' of
                Reveal th Refl ->
                    cong (SCons x) (trans (compFinSubShiftR x rest (renToSub th)) (idFinSubR m' rest))

-- | Associativity law for variable-substitution composition.
compFinSubAssoc ::
    forall {j :: Nat} {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (sub1 :: Sub Fin m n) ->
    foreach (sub2 :: Sub Fin k m) ->
    foreach (sub3 :: Sub Fin j k) ->
    compFinSub (compFinSub sub1 sub2) sub3 :~: compFinSub sub1 (compFinSub sub2 sub3)
compFinSubAssoc _ _ SNil = Refl
compFinSubAssoc sub1 sub2 (SCons i rest) =
    cong2 SCons (lookupCompFinSub sub1 sub2 i) (compFinSubAssoc sub1 sub2 rest)

-- | Functoriality of 'renToSub': embedding a composite thinning equals composing embedded substitutions.
renToSubComp ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (th1 :: Thin m n) ->
    foreach (th2 :: Thin k m) ->
    renToSub (compThin th1 th2) :~: compFinSub (renToSub th1) (renToSub th2)
renToSubComp TNil TNil = Refl
renToSubComp (TDrop th1) th2 =
    trans
        (cong shiftFinSub (renToSubComp th1 th2))
        (symShift (renToSub th1) (renToSub th2))
  where
    symShift ::
        forall {a' :: Nat} {b' :: Nat} {c' :: Nat}.
        foreach (s1 :: Sub Fin b' c') ->
        foreach (s2 :: Sub Fin a' b') ->
        shiftFinSub (compFinSub s1 s2) :~: compFinSub (shiftFinSub s1) s2
    symShift s1 s2 = case compFinSubShiftL s1 s2 of Refl -> Refl
renToSubComp (TKeep th1) (TDrop th2) =
    trans
        (cong shiftFinSub (renToSubComp th1 th2))
        ( case compFinSubShiftL (renToSub th1) (renToSub th2) of
            Refl -> case compFinSubShiftR FZ (shiftFinSub (renToSub th1)) (renToSub th2) of
                Refl -> Refl
        )
renToSubComp (TKeep th1) (TKeep th2) =
    cong
        (SCons FZ)
        ( trans
            (cong shiftFinSub (renToSubComp th1 th2))
            ( case compFinSubShiftL (renToSub th1) (renToSub th2) of
                Refl -> case compFinSubShiftR FZ (shiftFinSub (renToSub th1)) (renToSub th2) of
                    Refl -> Refl
            )
        )
