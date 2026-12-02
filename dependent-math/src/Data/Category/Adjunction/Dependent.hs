{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Adjunctions ('Adjunction') via unit, counit, and triangle identities;
natural hom-setoid bijections ('HomAdjunction'); two-way equivalence
('adjunctionToHomAdj', 'homAdjToAdjunction'); composition of adjunctions
('compAdjunction'); uniqueness of left and right adjoints up to natural
isomorphism ('leftAdjointUnique', 'rightAdjointUnique'); and concrete verified
adjunctions (setoid currying and the Peano addition/monus Galois connection).
-}
module Data.Category.Adjunction.Dependent (
    -- * Unit-counit adjunctions
    Adjunction (..),

    -- * Hom-setoid bijection adjunctions
    HomAdjTo,
    HomAdjFrom,
    HomAdjunction (..),

    -- * Equivalence between unit-counit and hom-bijection adjunctions
    AdjToHomTag,
    adjunctionToHomAdj,
    HomToEtaTag,
    HomToEpsTag,
    homAdjToAdjunction,

    -- * Composition of adjunctions
    CompAdjEtaTag,
    CompAdjEpsTag,
    compAdjunction,

    -- * Uniqueness of adjoints up to natural isomorphism
    RightAdjIsoTag,
    rightAdjointUnique,
    LeftAdjIsoTag,
    leftAdjointUnique,

    -- * Concrete verified adjunctions
    CurryUnitNT,
    CurryCounitNT,
    curryAdjunction,
    SingNat (..),
    SingNatTy,
    singNatSpec,
    singNatToKnown,
    NatLECat (..),
    NatLEDom,
    NatLECod,
    UnNatLE,
    minusNat,
    NatPlusLEF,
    NatMinusLEF,
    GaloisUnitNT,
    GaloisCounitNT,
    minusPlusGalois,
) where

import Data.Category.Dependent (CompMor, IdMor, MorEq, PreorderMor (..), ThinEq (..), compPreorder (..))
import Data.Category.Functor.Dependent (
    CatObj,
    CompF,
    Dict (..),
    EqMor (..),
    FMap,
    FObj,
    FunctorExtra,
    GenCat (..),
    GenFunctor (..),
    GenNatIso (..),
    GenNatTrans (..),
    IdF,
    IsGenCatIso (..),
    KnownPeano (..),
    NtComp,
    PropagatesObj (..),
    compCongL,
    compCongR,
    (~==),
 )
import Data.Category.Yoneda.Dependent (
    ApplySH,
    DiscreteSetoid,
    EqS (..),
    ExpSetoid,
    IsSetoid (..),
    ProdSetoid,
    SCarrier,
    SetoidExpF,
    SetoidFun (..),
    SetoidFunEq (..),
    SetoidHom (..),
    SetoidHomEq (..),
    SetoidProdF,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..), plus (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Prelude ()

{- Note [Adjunctions via unit/counit and hom-setoid bijections]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An adjunction @F -| G@ between categories @homC@ and @homD@ has two standard
presentations:

1. Unit-counit ('Adjunction'): natural transformations
   @eta : Id => G . F@ and @eps : F . G => Id@ satisfying the triangle
   identities @eps_{F a} . F eta_a == id_{F a}@ (zig) and
   @G eps_b . eta_{G b} == id_{G b}@ (zag).
2. Hom-setoid bijection ('HomAdjunction'): mutual-inverse maps between
   @homD (F a) b@ and @homC a (G b)@ that respect 'EqMor' and are natural in
   both @a@ and @b@.

Both presentations are equivalent ('adjunctionToHomAdj' and
'homAdjToAdjunction'), compose ('compAdjunction'), and determine each adjoint
uniquely up to natural isomorphism ('rightAdjointUnique', 'leftAdjointUnique').
-}

-- ---------------------------------------------------------------------------
-- Unit-counit adjunctions
-- ---------------------------------------------------------------------------

-- | Adjunction @F -| G@ given by unit @eta@, counit @eps@, and triangle identities.
data Adjunction
    (homC :: objC -> objC -> Type)
    (homD :: objD -> objD -> Type)
    (f :: Type)
    (g :: Type)
    (etaTag :: Type)
    (epsTag :: Type)
    where
    MkAdjunction ::
        forall
            {objC}
            {objD}
            {homC :: objC -> objC -> Type}
            {homD :: objD -> objD -> Type}
            {f :: Type}
            {g :: Type}
            {etaTag :: Type}
            {epsTag :: Type}.
        (GenFunctor f homC homD, GenFunctor g homD homC) =>
        GenNatTrans etaTag homC homC IdF (CompF g f homD) ->
        GenNatTrans epsTag homD homD (CompF f g homC) IdF ->
        ( forall (a :: objC).
          (CatObj homC a) =>
          EqMor
              homD
              (FObj f a)
              (FObj f a)
              ( CompMor
                  homD
                  (FObj f a)
                  (FObj (CompF f g homC) (FObj f a :: objD))
                  (FObj f a)
                  (NtComp epsTag homD homD (CompF f g homC) IdF (FObj f a))
                  (FMap f homC homD a (FObj (CompF g f homD) a) (NtComp etaTag homC homC IdF (CompF g f homD) a))
              )
              (IdMor homD (FObj f a))
        ) ->
        ( forall (b :: objD).
          (CatObj homD b) =>
          EqMor
              homC
              (FObj g b)
              (FObj g b)
              ( CompMor
                  homC
                  (FObj g b)
                  (FObj (CompF g f homD) (FObj g b :: objC))
                  (FObj g b)
                  (FMap g homD homC (FObj (CompF f g homC) b) b (NtComp epsTag homD homD (CompF f g homC) IdF b))
                  (NtComp etaTag homC homC IdF (CompF g f homD) (FObj g b))
              )
              (IdMor homC (FObj g b))
        ) ->
        Adjunction homC homD f g etaTag epsTag

-- ---------------------------------------------------------------------------
-- Hom-setoid bijection adjunctions
-- ---------------------------------------------------------------------------

-- | Forward map @homD (F a) b -> homC a (G b)@ of a tagged hom-bijection adjunction.
type family
    HomAdjTo
        (hTag :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (f :: Type)
        (g :: Type)
        (a :: objC)
        (b :: objD)
        (m :: homD (FObj f a) b) ::
        homC a (FObj g b)

-- | Backward map @homC a (G b) -> homD (F a) b@ of a tagged hom-bijection adjunction.
type family
    HomAdjFrom
        (hTag :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (f :: Type)
        (g :: Type)
        (a :: objC)
        (b :: objD)
        (n :: homC a (FObj g b)) ::
        homD (FObj f a) b

-- | Adjunction @F -| G@ presented as a natural bijection on hom-setoids.
data HomAdjunction
    (hTag :: Type)
    (homC :: objC -> objC -> Type)
    (homD :: objD -> objD -> Type)
    (f :: Type)
    (g :: Type)
    where
    MkHomAdjunction ::
        forall
            {objC}
            {objD}
            {hTag :: Type}
            {homC :: objC -> objC -> Type}
            {homD :: objD -> objD -> Type}
            {f :: Type}
            {g :: Type}.
        (GenFunctor f homC homD, GenFunctor g homD homC) =>
        ( forall (a :: objC) (b :: objD).
          (CatObj homC a, CatObj homD b) =>
          foreach (m :: homD (FObj f a) b) ->
          Inspect (HomAdjTo hTag homC homD f g a b m)
        ) ->
        ( forall (a :: objC) (b :: objD).
          (CatObj homC a, CatObj homD b) =>
          foreach (n :: homC a (FObj g b)) ->
          Inspect (HomAdjFrom hTag homC homD f g a b n)
        ) ->
        ( forall (a :: objC) (b :: objD).
          (CatObj homC a, CatObj homD b) =>
          foreach (m1 :: homD (FObj f a) b) ->
          foreach (m2 :: homD (FObj f a) b) ->
          EqMor homD (FObj f a) b m1 m2 ->
          EqMor homC a (FObj g b) (HomAdjTo hTag homC homD f g a b m1) (HomAdjTo hTag homC homD f g a b m2)
        ) ->
        ( forall (a :: objC) (b :: objD).
          (CatObj homC a, CatObj homD b) =>
          foreach (n1 :: homC a (FObj g b)) ->
          foreach (n2 :: homC a (FObj g b)) ->
          EqMor homC a (FObj g b) n1 n2 ->
          EqMor homD (FObj f a) b (HomAdjFrom hTag homC homD f g a b n1) (HomAdjFrom hTag homC homD f g a b n2)
        ) ->
        ( forall (a :: objC) (b :: objD).
          (CatObj homC a, CatObj homD b) =>
          foreach (n :: homC a (FObj g b)) ->
          EqMor homC a (FObj g b) (HomAdjTo hTag homC homD f g a b (HomAdjFrom hTag homC homD f g a b n)) n
        ) ->
        ( forall (a :: objC) (b :: objD).
          (CatObj homC a, CatObj homD b) =>
          foreach (m :: homD (FObj f a) b) ->
          EqMor homD (FObj f a) b (HomAdjFrom hTag homC homD f g a b (HomAdjTo hTag homC homD f g a b m)) m
        ) ->
        ( forall (a' :: objC) (a :: objC) (b :: objD).
          (CatObj homC a', CatObj homC a, CatObj homD b) =>
          foreach (m :: homD (FObj f a) b) ->
          foreach (h :: homC a' a) ->
          EqMor
              homC
              a'
              (FObj g b)
              (HomAdjTo hTag homC homD f g a' b (CompMor homD (FObj f a') (FObj f a) b m (FMap f homC homD a' a h)))
              (CompMor homC a' a (FObj g b) (HomAdjTo hTag homC homD f g a b m) h)
        ) ->
        ( forall (a :: objC) (b :: objD) (b' :: objD).
          (CatObj homC a, CatObj homD b, CatObj homD b') =>
          foreach (k :: homD b b') ->
          foreach (m :: homD (FObj f a) b) ->
          EqMor
              homC
              a
              (FObj g b')
              (HomAdjTo hTag homC homD f g a b' (CompMor homD (FObj f a) b b' k m))
              (CompMor homC a (FObj g b) (FObj g b') (FMap g homD homC b b' k) (HomAdjTo hTag homC homD f g a b m))
        ) ->
        HomAdjunction hTag homC homD f g

-- ---------------------------------------------------------------------------
-- Equivalence: Adjunction <-> HomAdjunction
-- ---------------------------------------------------------------------------

-- | Hom-bijection tag induced by a unit-counit adjunction with tags @etaTag@ and @epsTag@.
data AdjToHomTag (etaTag :: Type) (epsTag :: Type)

type instance
    HomAdjTo (AdjToHomTag etaTag epsTag) homC homD f g a b m =
        CompMor homC a (FObj (CompF g f homD) a) (FObj g b) (FMap g homD homC (FObj f a) b m) (NtComp etaTag homC homC IdF (CompF g f homD) a)

type instance
    HomAdjFrom (AdjToHomTag etaTag epsTag) homC homD f g a b n =
        CompMor homD (FObj f a) (FObj (CompF f g homC) b) b (NtComp epsTag homD homD (CompF f g homC) IdF b) (FMap f homC homD a (FObj g b) n)

adjToHomToFrom ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type} (a :: objC) (b :: objD).
    (CatObj homC a, CatObj homD b) =>
    Adjunction homC homD f g etaTag epsTag ->
    foreach (n :: homC a (FObj @objD @objC g b)) ->
    EqMor
        homC
        a
        (FObj @objD @objC g b)
        (HomAdjTo (AdjToHomTag etaTag epsTag) homC homD f g a b (HomAdjFrom (AdjToHomTag etaTag epsTag) homC homD f g a b n))
        n
adjToHomToFrom (MkAdjunction (MkGenNatTrans etaC etaNat) (MkGenNatTrans epsC _) _ zag) n =
    case fObjDict @objD @objC @g @homD @homC @b of
        Dict -> case fObjDict @objC @objD @f @homC @homD @a of
            Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g b) of
                Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a) of
                    Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj (CompF f g homC) b) of
                        Dict -> case epsC @b of
                            Reveal eb Refl -> case etaC @a of
                                Reveal ea Refl -> case etaC @(FObj @objD @objC g b) of
                                    Reveal eGb Refl -> case fMapSpec @objC @objD @f @homC @homD n of
                                        Reveal fn Refl -> case compSpec @objD @homD eb fn of
                                            Reveal ebfn Refl -> case fMapSpec @objD @objC @g @homD @homC ebfn of
                                                Reveal gEbfn Refl -> case fMapSpec @objD @objC @g @homD @homC eb of
                                                    Reveal gEb Refl -> case fMapSpec @objD @objC @g @homD @homC fn of
                                                        Reveal gFn Refl -> case compSpec @objC @homC gEb gFn of
                                                            Reveal gEbGFn Refl -> case compSpec @objC @homC gFn ea of
                                                                Reveal gFnEa Refl -> case compSpec @objC @homC eGb n of
                                                                    Reveal eGbN Refl -> case compSpec @objC @homC gEb eGb of
                                                                        Reveal gEbEGb Refl -> case idSpec @objC @homC @(FObj @objD @objC g b) of
                                                                            Reveal idGb Refl ->
                                                                                compCongL gEbfn gEbGFn ea (fMapComp @objD @objC @g @homD @homC eb fn)
                                                                                    ~== compAssocE gEb gFn ea
                                                                                    ~== compCongR gEb gFnEa eGbN (eqSym (etaNat n))
                                                                                    ~== eqSym (compAssocE gEb eGb n)
                                                                                    ~== compCongL gEbEGb idGb n (zag @b)
                                                                                    ~== idLeftE n

adjToHomFromTo ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type} (a :: objC) (b :: objD).
    (CatObj homC a, CatObj homD b) =>
    Adjunction homC homD f g etaTag epsTag ->
    foreach (m :: homD (FObj @objC @objD f a) b) ->
    EqMor
        homD
        (FObj @objC @objD f a)
        b
        (HomAdjFrom (AdjToHomTag etaTag epsTag) homC homD f g a b (HomAdjTo (AdjToHomTag etaTag epsTag) homC homD f g a b m))
        m
adjToHomFromTo (MkAdjunction (MkGenNatTrans etaC _) (MkGenNatTrans epsC epsNat) zig _) m =
    case fObjDict @objC @objD @f @homC @homD @a of
        Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a) of
            Dict -> case fObjDict @objD @objC @g @homD @homC @b of
                Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj (CompF g f homD) a) of
                    Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g b) of
                        Dict -> case etaC @a of
                            Reveal ea Refl -> case epsC @b of
                                Reveal eb Refl -> case epsC @(FObj @objC @objD f a) of
                                    Reveal eFa Refl -> case fMapSpec @objD @objC @g @homD @homC m of
                                        Reveal gm Refl -> case compSpec @objC @homC gm ea of
                                            Reveal gmea Refl -> case fMapSpec @objC @objD @f @homC @homD gmea of
                                                Reveal fGmea Refl -> case fMapSpec @objC @objD @f @homC @homD gm of
                                                    Reveal fGm Refl -> case fMapSpec @objC @objD @f @homC @homD ea of
                                                        Reveal fEa Refl -> case compSpec @objD @homD fGm fEa of
                                                            Reveal fGmFEa Refl -> case compSpec @objD @homD eb fGm of
                                                                Reveal ebFGm Refl -> case compSpec @objD @homD m eFa of
                                                                    Reveal mEFa Refl -> case compSpec @objD @homD eFa fEa of
                                                                        Reveal eFaFEa Refl -> case idSpec @objD @homD @(FObj @objC @objD f a) of
                                                                            Reveal idFa Refl ->
                                                                                compCongR eb fGmea fGmFEa (fMapComp @objC @objD @f @homC @homD gm ea)
                                                                                    ~== eqSym (compAssocE eb fGm fEa)
                                                                                    ~== compCongL ebFGm mEFa fEa (epsNat m)
                                                                                    ~== compAssocE m eFa fEa
                                                                                    ~== compCongR m eFaFEa idFa (zig @a)
                                                                                    ~== idRightE m

-- | Convert a unit-counit 'Adjunction' into a natural 'HomAdjunction'.
adjunctionToHomAdj ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type}.
    Adjunction homC homD f g etaTag epsTag ->
    HomAdjunction (AdjToHomTag etaTag epsTag) homC homD f g
adjunctionToHomAdj adj@(MkAdjunction (MkGenNatTrans etaC etaNat) (MkGenNatTrans epsC _) _ _) =
    MkHomAdjunction
        ( \ @a @b m -> case fObjDict @objC @objD @f @homC @homD @a of
            Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a) of
                Dict -> case fObjDict @objD @objC @g @homD @homC @b of
                    Dict -> case fMapSpec @objD @objC @g @homD @homC m of
                        Reveal gm Refl -> case etaC @a of
                            Reveal ea Refl -> compSpec @objC @homC gm ea
        )
        ( \ @a @b n -> case fObjDict @objD @objC @g @homD @homC @b of
            Dict -> case fObjDict @objC @objD @f @homC @homD @a of
                Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g b) of
                    Dict -> case epsC @b of
                        Reveal eb Refl -> case fMapSpec @objC @objD @f @homC @homD n of
                            Reveal fn Refl -> compSpec @objD @homD eb fn
        )
        ( \ @a @b m1 m2 eqM -> case fObjDict @objC @objD @f @homC @homD @a of
            Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a) of
                Dict -> case fObjDict @objD @objC @g @homD @homC @b of
                    Dict -> case fMapSpec @objD @objC @g @homD @homC m1 of
                        Reveal gm1 Refl -> case fMapSpec @objD @objC @g @homD @homC m2 of
                            Reveal gm2 Refl -> case etaC @a of
                                Reveal ea Refl -> compCongL gm1 gm2 ea (fMapCong @objD @objC @g @homD @homC m1 m2 eqM)
        )
        ( \ @a @b n1 n2 eqN -> case fObjDict @objD @objC @g @homD @homC @b of
            Dict -> case fObjDict @objC @objD @f @homC @homD @a of
                Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g b) of
                    Dict -> case epsC @b of
                        Reveal eb Refl -> case fMapSpec @objC @objD @f @homC @homD n1 of
                            Reveal fn1 Refl -> case fMapSpec @objC @objD @f @homC @homD n2 of
                                Reveal fn2 Refl -> compCongR eb fn1 fn2 (fMapCong @objC @objD @f @homC @homD n1 n2 eqN)
        )
        (\ @a @b n -> adjToHomToFrom @a @b adj n)
        (\ @a @b m -> adjToHomFromTo @a @b adj m)
        ( \ @a' @a @b m h -> case fObjDict @objC @objD @f @homC @homD @a' of
            Dict -> case fObjDict @objC @objD @f @homC @homD @a of
                Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a') of
                    Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a) of
                        Dict -> case fObjDict @objD @objC @g @homD @homC @b of
                            Dict -> case fMapSpec @objC @objD @f @homC @homD h of
                                Reveal fh Refl -> case compSpec @objD @homD m fh of
                                    Reveal mfh Refl -> case fMapSpec @objD @objC @g @homD @homC mfh of
                                        Reveal gMfh Refl -> case fMapSpec @objD @objC @g @homD @homC m of
                                            Reveal gm Refl -> case fMapSpec @objD @objC @g @homD @homC fh of
                                                Reveal gFh Refl -> case compSpec @objC @homC gm gFh of
                                                    Reveal gmGFh Refl -> case etaC @a' of
                                                        Reveal ea' Refl -> case etaC @a of
                                                            Reveal ea Refl -> case compSpec @objC @homC gFh ea' of
                                                                Reveal gFhEa' Refl -> case compSpec @objC @homC ea h of
                                                                    Reveal eaH Refl ->
                                                                        compCongL gMfh gmGFh ea' (fMapComp @objD @objC @g @homD @homC m fh)
                                                                            ~== compAssocE gm gFh ea'
                                                                            ~== compCongR gm gFhEa' eaH (eqSym (etaNat h))
                                                                            ~== eqSym (compAssocE gm ea h)
        )
        ( \ @a @b @b' k m -> case fObjDict @objC @objD @f @homC @homD @a of
            Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a) of
                Dict -> case fObjDict @objD @objC @g @homD @homC @b of
                    Dict -> case fObjDict @objD @objC @g @homD @homC @b' of
                        Dict -> case compSpec @objD @homD k m of
                            Reveal km Refl -> case fMapSpec @objD @objC @g @homD @homC km of
                                Reveal gKm Refl -> case fMapSpec @objD @objC @g @homD @homC k of
                                    Reveal gk Refl -> case fMapSpec @objD @objC @g @homD @homC m of
                                        Reveal gm Refl -> case compSpec @objC @homC gk gm of
                                            Reveal gkGm Refl -> case etaC @a of
                                                Reveal ea Refl ->
                                                    compCongL gKm gkGm ea (fMapComp @objD @objC @g @homD @homC k m)
                                                        ~== compAssocE gk gm ea
        )

-- | Unit natural transformation tag induced by a 'HomAdjunction'.
data HomToEtaTag (hTag :: Type)

-- | Counit natural transformation tag induced by a 'HomAdjunction'.
data HomToEpsTag (hTag :: Type)

type instance
    NtComp (HomToEtaTag hTag) homC homC IdF (CompF g f homD) a =
        HomAdjTo hTag homC homD f g a (FObj f a) (IdMor homD (FObj f a))

type instance
    NtComp (HomToEpsTag hTag) homD homD (CompF f g homC) IdF b =
        HomAdjFrom hTag homC homD f g (FObj g b) b (IdMor homC (FObj g b))

-- | Convert a natural 'HomAdjunction' into a unit-counit 'Adjunction'.
homAdjToAdjunction ::
    forall {objC} {objD} {hTag :: Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type}.
    HomAdjunction hTag homC homD f g ->
    Adjunction homC homD f g (HomToEtaTag hTag) (HomToEpsTag hTag)
homAdjToAdjunction (MkHomAdjunction toS fromS toCong fromCong toFrom fromTo toNatL toNatR) =
    MkAdjunction etaNT epsNT (\ @a -> zigProof @a) (\ @b -> zagProof @b)
  where
    etaNT :: GenNatTrans (HomToEtaTag hTag) homC homC IdF (CompF g f homD)
    etaNT =
        MkGenNatTrans
            ( \ @a -> case fObjDict @objC @objD @f @homC @homD @a of
                Dict -> case idSpec @objD @homD @(FObj @objC @objD f a) of
                    Reveal idFa Refl -> toS @a @(FObj @objC @objD f a) idFa
            )
            ( \ @a @b h -> case fObjDict @objC @objD @f @homC @homD @a of
                Dict -> case fObjDict @objC @objD @f @homC @homD @b of
                    Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a) of
                        Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f b) of
                            Dict -> case idSpec @objD @homD @(FObj @objC @objD f a) of
                                Reveal idFa Refl -> case idSpec @objD @homD @(FObj @objC @objD f b) of
                                    Reveal idFb Refl -> case fMapSpec @objC @objD @f @homC @homD h of
                                        Reveal fh Refl -> case compSpec @objD @homD idFb fh of
                                            Reveal idFbFh Refl -> case compSpec @objD @homD fh idFa of
                                                Reveal fhIdFa Refl ->
                                                    eqSym (toNatL @a @b @(FObj @objC @objD f b) idFb h)
                                                        ~== toCong @a @(FObj @objC @objD f b) idFbFh fhIdFa (idLeftE fh ~== eqSym (idRightE fh))
                                                        ~== toNatR @a @(FObj @objC @objD f a) @(FObj @objC @objD f b) fh idFa
            )

    epsNT :: GenNatTrans (HomToEpsTag hTag) homD homD (CompF f g homC) IdF
    epsNT =
        MkGenNatTrans
            ( \ @b -> case fObjDict @objD @objC @g @homD @homC @b of
                Dict -> case idSpec @objC @homC @(FObj @objD @objC g b) of
                    Reveal idGb Refl -> fromS @(FObj @objD @objC g b) @b idGb
            )
            ( \ @a @b k -> case fObjDict @objD @objC @g @homD @homC @a of
                Dict -> case fObjDict @objD @objC @g @homD @homC @b of
                    Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g a) of
                        Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g b) of
                            Dict -> case idSpec @objC @homC @(FObj @objD @objC g a) of
                                Reveal idGa Refl -> case idSpec @objC @homC @(FObj @objD @objC g b) of
                                    Reveal idGb Refl -> case fromS @(FObj @objD @objC g a) @a idGa of
                                        Reveal epsA Refl -> case fromS @(FObj @objD @objC g b) @b idGb of
                                            Reveal epsB Refl -> case fMapSpec @objD @objC @g @homD @homC k of
                                                Reveal gk Refl -> case fMapSpec @objC @objD @f @homC @homD gk of
                                                    Reveal fGk Refl -> case compSpec @objD @homD epsB fGk of
                                                        Reveal lhs Refl -> case compSpec @objD @homD k epsA of
                                                            Reveal rhs Refl -> case toS @(FObj @objD @objC g a) @b lhs of
                                                                Reveal toLhs Refl -> case toS @(FObj @objD @objC g a) @b rhs of
                                                                    Reveal toRhs Refl -> case toS @(FObj @objD @objC g b) @b epsB of
                                                                        Reveal toEpsB Refl -> case toS @(FObj @objD @objC g a) @a epsA of
                                                                            Reveal toEpsA Refl ->
                                                                                let eqTo =
                                                                                        toNatL @(FObj @objD @objC g a) @(FObj @objD @objC g b) @b epsB gk
                                                                                            ~== compCongL toEpsB idGb gk (toFrom @(FObj @objD @objC g b) @b idGb)
                                                                                            ~== idLeftE gk
                                                                                            ~== eqSym (idRightE gk)
                                                                                            ~== compCongR gk idGa toEpsA (eqSym (toFrom @(FObj @objD @objC g a) @a idGa))
                                                                                            ~== eqSym (toNatR @(FObj @objD @objC g a) @a @b k epsA)
                                                                                 in eqSym (fromTo @(FObj @objD @objC g a) @b lhs)
                                                                                        ~== fromCong @(FObj @objD @objC g a) @b toLhs toRhs eqTo
                                                                                        ~== fromTo @(FObj @objD @objC g a) @b rhs
            )

    zigProof ::
        forall (a :: objC).
        (CatObj homC a) =>
        EqMor
            homD
            (FObj @objC @objD f a)
            (FObj @objC @objD f a)
            ( CompMor
                homD
                (FObj @objC @objD f a)
                (FObj (CompF f g homC) (FObj @objC @objD f a))
                (FObj @objC @objD f a)
                (HomAdjFrom hTag homC homD f g (FObj (CompF g f homD) a) (FObj @objC @objD f a) (IdMor homC (FObj (CompF g f homD) a)))
                (FMap f homC homD a (FObj (CompF g f homD) a) (HomAdjTo hTag homC homD f g a (FObj @objC @objD f a) (IdMor homD (FObj @objC @objD f a))))
            )
            (IdMor homD (FObj @objC @objD f a))
    zigProof = case fObjDict @objC @objD @f @homC @homD @a of
        Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f a) of
            Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj (CompF g f homD) a) of
                Dict -> case idSpec @objD @homD @(FObj @objC @objD f a) of
                    Reveal idFa Refl -> case idSpec @objC @homC @(FObj (CompF g f homD) a) of
                        Reveal idGfa Refl -> case toS @a @(FObj @objC @objD f a) idFa of
                            Reveal etaA Refl -> case fromS @(FObj (CompF g f homD) a) @(FObj @objC @objD f a) idGfa of
                                Reveal epsFa Refl -> case fMapSpec @objC @objD @f @homC @homD etaA of
                                    Reveal fEtaA Refl -> case compSpec @objD @homD epsFa fEtaA of
                                        Reveal lhs Refl -> case toS @a @(FObj @objC @objD f a) lhs of
                                            Reveal toLhs Refl -> case toS @(FObj (CompF g f homD) a) @(FObj @objC @objD f a) epsFa of
                                                Reveal toEpsFa Refl ->
                                                    let eqTo =
                                                            toNatL @a @(FObj (CompF g f homD) a) @(FObj @objC @objD f a) epsFa etaA
                                                                ~== compCongL toEpsFa idGfa etaA (toFrom @(FObj (CompF g f homD) a) @(FObj @objC @objD f a) idGfa)
                                                                ~== idLeftE etaA
                                                     in eqSym (fromTo @a @(FObj @objC @objD f a) lhs)
                                                            ~== fromCong @a @(FObj @objC @objD f a) toLhs etaA eqTo
                                                            ~== fromTo @a @(FObj @objC @objD f a) idFa

    zagProof ::
        forall (b :: objD).
        (CatObj homD b) =>
        EqMor
            homC
            (FObj @objD @objC g b)
            (FObj @objD @objC g b)
            ( CompMor
                homC
                (FObj @objD @objC g b)
                (FObj (CompF g f homD) (FObj @objD @objC g b))
                (FObj @objD @objC g b)
                (FMap g homD homC (FObj (CompF f g homC) b) b (HomAdjFrom hTag homC homD f g (FObj @objD @objC g b) b (IdMor homC (FObj @objD @objC g b))))
                (HomAdjTo hTag homC homD f g (FObj @objD @objC g b) (FObj (CompF f g homC) b) (IdMor homD (FObj (CompF f g homC) b)))
            )
            (IdMor homC (FObj @objD @objC g b))
    zagProof = case fObjDict @objD @objC @g @homD @homC @b of
        Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g b) of
            Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj (CompF f g homC) b) of
                Dict -> case idSpec @objC @homC @(FObj @objD @objC g b) of
                    Reveal idGb Refl -> case idSpec @objD @homD @(FObj (CompF f g homC) b) of
                        Reveal idFgb Refl -> case fromS @(FObj @objD @objC g b) @b idGb of
                            Reveal epsB Refl -> case compSpec @objD @homD epsB idFgb of
                                Reveal epsBId Refl ->
                                    eqSym (toNatR @(FObj @objD @objC g b) @(FObj (CompF f g homC) b) @b epsB idFgb)
                                        ~== toCong @(FObj @objD @objC g b) @b epsBId epsB (idRightE epsB)
                                        ~== toFrom @(FObj @objD @objC g b) @b idGb

-- ---------------------------------------------------------------------------
-- Composition of adjunctions
-- ---------------------------------------------------------------------------

-- | Composite unit tag for @(F2 . F1) -| (G1 . G2)@: @G1 eta2_{F1 a} . eta1_a@.
data CompAdjEtaTag (eta1Tag :: Type) (eta2Tag :: Type) (f1 :: Type) (g1 :: Type) (homD :: objD -> objD -> Type)

-- | Composite counit tag for @(F2 . F1) -| (G1 . G2)@: @eps2_e . F2 eps1_{G2 e}@.
data CompAdjEpsTag (eps1Tag :: Type) (eps2Tag :: Type) (f2 :: Type) (g2 :: Type) (homD :: objD -> objD -> Type)

type instance
    NtComp (CompAdjEtaTag eta1Tag eta2Tag f1 g1 (homD :: objD -> objD -> Type)) (homC :: objC -> objC -> Type) homC IdF (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) (homE :: objE -> objE -> Type)) a =
        CompMor
            homC
            a
            (FObj (CompF g1 f1 homD) a)
            (FObj (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a)
            (FMap g1 homD homC (FObj f1 a :: objD) (FObj (CompF g2 f2 homE) (FObj f1 a :: objD)) (NtComp eta2Tag homD homD IdF (CompF g2 f2 homE) (FObj f1 a :: objD)))
            (NtComp eta1Tag homC homC IdF (CompF g1 f1 homD) a)

type instance
    NtComp (CompAdjEpsTag eps1Tag eps2Tag f2 g2 (homD :: objD -> objD -> Type)) (homE :: objE -> objE -> Type) homE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) (homC :: objC -> objC -> Type)) IdF e =
        CompMor
            homE
            (FObj (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) e)
            (FObj (CompF f2 g2 homD) e)
            e
            (NtComp eps2Tag homE homE (CompF f2 g2 homD) IdF e)
            (FMap f2 homD homE (FObj (CompF f1 g1 homC) (FObj g2 e :: objD)) (FObj g2 e :: objD) (NtComp eps1Tag homD homD (CompF f1 g1 homC) IdF (FObj g2 e :: objD)))

compZigInner ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (a :: objC).
    (CatObj homC a) =>
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    EqMor
        homD
        (FObj @objC @objD f1 a)
        (FObj (CompF g2 f2 homE) (FObj @objC @objD f1 a))
        ( CompMor
            homD
            (FObj @objC @objD f1 a)
            (FObj @objD @objD (CompF f1 g1 homC) (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)))
            (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a))
            (NtComp eps1Tag homD homD (CompF f1 g1 homC) IdF (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)))
            ( FMap
                f1
                homC
                homD
                a
                (FObj @objD @objC (CompF g1 (CompF g2 f2 homE) homD) (FObj @objC @objD f1 a))
                (NtComp (CompAdjEtaTag eta1Tag eta2Tag f1 g1 homD) homC homC IdF (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a)
            )
        )
        (NtComp eta2Tag homD homD IdF (CompF g2 f2 homE) (FObj @objC @objD f1 a))
compZigInner
    (MkAdjunction (MkGenNatTrans eta1C _) (MkGenNatTrans eps1C eps1Nat) zig1 _)
    (MkAdjunction (MkGenNatTrans eta2C _) _ _ _) =
        case fObjDict @objC @objD @f1 @homC @homD @a of
            Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objC @objD f1 a) of
                Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj @objD @objE f2 (FObj @objC @objD f1 a)) of
                    Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objC @objD f1 a) of
                        Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                            Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g1 f1 homD) a) of
                                Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj @objD @objC g1 (FObj (CompF g2 f2 homE) (FObj @objC @objD f1 a))) of
                                    Dict -> case eta1C @a of
                                        Reveal e1a Refl -> case eta2C @(FObj @objC @objD f1 a) of
                                            Reveal e2fa Refl -> case eps1C @(FObj @objC @objD f1 a) of
                                                Reveal ep1fa Refl -> case eps1C @(FObj (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                                                    Reveal ep1g2 Refl -> case fMapSpec @objD @objC @g1 @homD @homC e2fa of
                                                        Reveal g1e2 Refl -> case compSpec @objC @homC g1e2 e1a of
                                                            Reveal etaComp Refl -> case fMapSpec @objC @objD @f1 @homC @homD etaComp of
                                                                Reveal f1EtaComp Refl -> case fMapSpec @objC @objD @f1 @homC @homD g1e2 of
                                                                    Reveal f1g1e2 Refl -> case fMapSpec @objC @objD @f1 @homC @homD e1a of
                                                                        Reveal f1e1a Refl -> case compSpec @objD @homD f1g1e2 f1e1a of
                                                                            Reveal f1g1_f1e1 Refl -> case compSpec @objD @homD ep1g2 f1g1e2 of
                                                                                Reveal ep1g2_f1g1 Refl -> case compSpec @objD @homD e2fa ep1fa of
                                                                                    Reveal e2_ep1 Refl -> case compSpec @objD @homD ep1fa f1e1a of
                                                                                        Reveal ep1_f1e1 Refl -> case idSpec @objD @homD @(FObj @objC @objD f1 a) of
                                                                                            Reveal idFa Refl ->
                                                                                                compCongR ep1g2 f1EtaComp f1g1_f1e1 (fMapComp @objC @objD @f1 @homC @homD g1e2 e1a)
                                                                                                    ~== eqSym (compAssocE ep1g2 f1g1e2 f1e1a)
                                                                                                    ~== compCongL ep1g2_f1g1 e2_ep1 f1e1a (eps1Nat e2fa)
                                                                                                    ~== compAssocE e2fa ep1fa f1e1a
                                                                                                    ~== compCongR e2fa ep1_f1e1 idFa (zig1 @a)
                                                                                                    ~== idRightE e2fa

compZagInner ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (e :: objE).
    (CatObj homE e) =>
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    EqMor
        homD
        (FObj (CompF f1 g1 homC) (FObj @objE @objD g2 e))
        (FObj @objE @objD g2 e)
        ( CompMor
            homD
            (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e))
            (FObj @objD @objD (CompF g2 f2 homE) (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)))
            (FObj @objE @objD g2 e)
            ( FMap
                g2
                homE
                homD
                (FObj @objD @objE f2 (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)))
                e
                (NtComp (CompAdjEpsTag eps1Tag eps2Tag f2 g2 homD) homE homE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) IdF e)
            )
            (NtComp eta2Tag homD homD IdF (CompF g2 f2 homE) (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)))
        )
        (NtComp eps1Tag homD homD (CompF f1 g1 homC) IdF (FObj @objE @objD g2 e))
compZagInner
    (MkAdjunction _ (MkGenNatTrans eps1C _) _ _)
    (MkAdjunction (MkGenNatTrans eta2C eta2Nat) (MkGenNatTrans eps2C _) _ zag2) =
        case fObjDict @objE @objD @g2 @homE @homD @e of
            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objE @objD g2 e) of
                Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g1 g2 homD) e) of
                    Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objE @objD g2 e) of
                        Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                            Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj (CompF f2 g2 homD) e) of
                                Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj @objD @objE f2 (FObj (CompF f1 g1 homC) (FObj @objE @objD g2 e))) of
                                    Dict -> case eps2C @e of
                                        Reveal ep2e Refl -> case eps1C @(FObj @objE @objD g2 e) of
                                            Reveal ep1g2e Refl -> case eta2C @(FObj @objE @objD g2 e) of
                                                Reveal e2g2e Refl -> case eta2C @(FObj (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                                                    Reveal e2f1g1 Refl -> case fMapSpec @objD @objE @f2 @homD @homE ep1g2e of
                                                        Reveal f2ep1 Refl -> case compSpec @objE @homE ep2e f2ep1 of
                                                            Reveal epsComp Refl -> case fMapSpec @objE @objD @g2 @homE @homD epsComp of
                                                                Reveal g2EpsComp Refl -> case fMapSpec @objE @objD @g2 @homE @homD ep2e of
                                                                    Reveal g2ep2 Refl -> case fMapSpec @objE @objD @g2 @homE @homD f2ep1 of
                                                                        Reveal g2f2ep1 Refl -> case compSpec @objD @homD g2ep2 g2f2ep1 of
                                                                            Reveal g2ep2_g2f2 Refl -> case compSpec @objD @homD g2f2ep1 e2f1g1 of
                                                                                Reveal g2f2_e2 Refl -> case compSpec @objD @homD e2g2e ep1g2e of
                                                                                    Reveal e2_ep1 Refl -> case compSpec @objD @homD g2ep2 e2g2e of
                                                                                        Reveal g2ep2_e2g2 Refl -> case idSpec @objD @homD @(FObj @objE @objD g2 e) of
                                                                                            Reveal idG2e Refl ->
                                                                                                compCongL g2EpsComp g2ep2_g2f2 e2f1g1 (fMapComp @objE @objD @g2 @homE @homD ep2e f2ep1)
                                                                                                    ~== compAssocE g2ep2 g2f2ep1 e2f1g1
                                                                                                    ~== compCongR g2ep2 g2f2_e2 e2_ep1 (eqSym (eta2Nat ep1g2e))
                                                                                                    ~== eqSym (compAssocE g2ep2 e2g2e ep1g2e)
                                                                                                    ~== compCongL g2ep2_e2g2 idG2e ep1g2e (zag2 @e)
                                                                                                    ~== idLeftE ep1g2e

-- | Lift a commuting square @a . b == c . d@ through a functor @K@: @K a . K b == K c . K d@.
liftSquare ::
    forall {objA} {objB} (k :: Type) (homA :: objA -> objA -> Type) (homB :: objB -> objB -> Type)
           {x :: objA} {y :: objA} {z :: objA} {w :: objA}.
    (GenFunctor k homA homB, CatObj homA x, CatObj homA y, CatObj homA z, CatObj homA w) =>
    foreach (a :: homA y w) ->
    foreach (b :: homA x y) ->
    foreach (c :: homA z w) ->
    foreach (d :: homA x z) ->
    EqMor homA x w (CompMor homA x y w a b) (CompMor homA x z w c d) ->
    EqMor
        homB
        (FObj @objA @objB k x)
        (FObj @objA @objB k w)
        (CompMor homB (FObj @objA @objB k x) (FObj @objA @objB k y) (FObj @objA @objB k w) (FMap k homA homB y w a) (FMap k homA homB x y b))
        (CompMor homB (FObj @objA @objB k x) (FObj @objA @objB k z) (FObj @objA @objB k w) (FMap k homA homB z w c) (FMap k homA homB x z d))
liftSquare a b c d eqSq =
    case fObjDict @objA @objB @k @homA @homB @x of
        Dict -> case fObjDict @objA @objB @k @homA @homB @w of
            Dict -> case compSpec @objA @homA a b of
                Reveal ab Refl -> case compSpec @objA @homA c d of
                    Reveal cd Refl ->
                        eqSym (fMapComp @objA @objB @k @homA @homB a b)
                            ~== fMapCong @objA @objB @k @homA @homB ab cd eqSq
                            ~== fMapComp @objA @objB @k @homA @homB c d

-- | Paste two commuting squares horizontally:
-- given @q . r == s . t@ and @p . s == u . v@, prove @(p . q) . r == u . (v . t)@.
pasteSquares ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj} {c :: obj} {d :: obj} {e :: obj} {f :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d, CatObj hom e, CatObj hom f) =>
    foreach (p :: hom e f) ->
    foreach (q :: hom b e) ->
    foreach (r :: hom a b) ->
    foreach (s :: hom c e) ->
    foreach (t :: hom a c) ->
    foreach (u :: hom d f) ->
    foreach (v :: hom c d) ->
    EqMor hom a e (CompMor hom a b e q r) (CompMor hom a c e s t) ->
    EqMor hom c f (CompMor hom c e f p s) (CompMor hom c d f u v) ->
    EqMor hom a f (CompMor hom a b f (CompMor hom b e f p q) r) (CompMor hom a c f (CompMor hom c d f u v) t)
pasteSquares p q r s t u v eq1 eq2 =
    case compSpec @obj @hom q r of
        Reveal qr Refl -> case compSpec @obj @hom s t of
            Reveal st Refl -> case compSpec @obj @hom p s of
                Reveal ps Refl -> case compSpec @obj @hom u v of
                    Reveal uv Refl ->
                        compAssocE p q r
                            ~== compCongR p qr st eq1
                            ~== eqSym (compAssocE p s t)
                            ~== compCongL ps uv t eq2

compEtaNat ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (a :: objC)
        (b :: objC).
    (CatObj homC a, CatObj homC b) =>
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    foreach (h :: homC a b) ->
    EqMor
        homC
        a
        (FObj (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) b)
        ( CompMor
            homC
            a
            b
            (FObj (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) b)
            (NtComp (CompAdjEtaTag eta1Tag eta2Tag f1 g1 homD) homC homC IdF (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) b)
            h
        )
        ( CompMor
            homC
            a
            (FObj (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a)
            (FObj (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) b)
            (FMap (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) homC homC a b h)
            (NtComp (CompAdjEtaTag eta1Tag eta2Tag f1 g1 homD) homC homC IdF (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a)
        )
compEtaNat
    (MkAdjunction (MkGenNatTrans eta1C eta1Nat) _ _ _)
    (MkAdjunction (MkGenNatTrans eta2C eta2Nat) _ _ _)
    h =
        case fObjDict @objC @objD @f1 @homC @homD @a of
            Dict -> case fObjDict @objC @objD @f1 @homC @homD @b of
                Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objC @objD f1 a) of
                    Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objC @objD f1 b) of
                        Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj @objD @objE f2 (FObj @objC @objD f1 a)) of
                            Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj @objD @objE f2 (FObj @objC @objD f1 b)) of
                                Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objC @objD f1 a) of
                                    Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objC @objD f1 b) of
                                        Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                                            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj (CompF g2 f2 homE) (FObj @objC @objD f1 b)) of
                                                Dict -> case fMapSpec @objC @objD @f1 @homC @homD h of
                                                    Reveal f1h Refl -> case fMapSpec @objD @objE @f2 @homD @homE f1h of
                                                        Reveal f2f1h Refl -> case fMapSpec @objE @objD @g2 @homE @homD f2f1h of
                                                            Reveal g2f2f1h Refl -> case fMapSpec @objD @objC @g1 @homD @homC f1h of
                                                                Reveal g1f1h Refl -> case fMapSpec @objD @objC @g1 @homD @homC g2f2f1h of
                                                                    Reveal g1g2f2f1h Refl -> case eta1C @a of
                                                                        Reveal e1a Refl -> case eta1C @b of
                                                                            Reveal e1b Refl -> case eta2C @(FObj @objC @objD f1 a) of
                                                                                Reveal e2a Refl -> case eta2C @(FObj @objC @objD f1 b) of
                                                                                    Reveal e2b Refl -> case fMapSpec @objD @objC @g1 @homD @homC e2a of
                                                                                        Reveal g1e2a Refl -> case fMapSpec @objD @objC @g1 @homD @homC e2b of
                                                                                            Reveal g1e2b Refl ->
                                                                                                pasteSquares @homC g1e2b e1b h g1f1h e1a g1g2f2f1h g1e2a (eta1Nat h) (liftSquare @g1 @homD @homC e2b f1h g2f2f1h e2a (eta2Nat f1h))
                                                                                                    ~== compAssocE g1g2f2f1h g1e2a e1a

compEpsNat ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (a :: objE)
        (b :: objE).
    (CatObj homE a, CatObj homE b) =>
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    foreach (k :: homE a b) ->
    EqMor
        homE
        (FObj (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) a)
        b
        ( CompMor
            homE
            (FObj (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) a)
            (FObj (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) b)
            b
            (NtComp (CompAdjEpsTag eps1Tag eps2Tag f2 g2 homD) homE homE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) IdF b)
            (FMap (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) homE homE a b k)
        )
        ( CompMor
            homE
            (FObj (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) a)
            a
            b
            k
            (NtComp (CompAdjEpsTag eps1Tag eps2Tag f2 g2 homD) homE homE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) IdF a)
        )
compEpsNat
    (MkAdjunction _ (MkGenNatTrans eps1C eps1Nat) _ _)
    (MkAdjunction _ (MkGenNatTrans eps2C eps2Nat) _ _)
    k =
        case fObjDict @objE @objD @g2 @homE @homD @a of
            Dict -> case fObjDict @objE @objD @g2 @homE @homD @b of
                Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objE @objD g2 a) of
                    Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objE @objD g2 b) of
                        Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g1 g2 homD) a) of
                            Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g1 g2 homD) b) of
                                Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objE @objD g2 a) of
                                    Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objE @objD g2 b) of
                                        Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj (CompF f1 g1 homC) (FObj @objE @objD g2 a)) of
                                            Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj (CompF f1 g1 homC) (FObj @objE @objD g2 b)) of
                                                Dict -> case fMapSpec @objE @objD @g2 @homE @homD k of
                                                    Reveal g2k Refl -> case fMapSpec @objD @objC @g1 @homD @homC g2k of
                                                        Reveal g1g2k Refl -> case fMapSpec @objC @objD @f1 @homC @homD g1g2k of
                                                            Reveal f1g1g2k Refl -> case fMapSpec @objD @objE @f2 @homD @homE g2k of
                                                                Reveal f2g2k Refl -> case fMapSpec @objD @objE @f2 @homD @homE f1g1g2k of
                                                                    Reveal f2f1g1g2k Refl -> case eps2C @a of
                                                                        Reveal ep2a Refl -> case eps2C @b of
                                                                            Reveal ep2b Refl -> case eps1C @(FObj @objE @objD g2 a) of
                                                                                Reveal ep1a Refl -> case eps1C @(FObj @objE @objD g2 b) of
                                                                                    Reveal ep1b Refl -> case fMapSpec @objD @objE @f2 @homD @homE ep1a of
                                                                                        Reveal f2ep1a Refl -> case fMapSpec @objD @objE @f2 @homD @homE ep1b of
                                                                                            Reveal f2ep1b Refl ->
                                                                                                pasteSquares @homE ep2b f2ep1b f2f1g1g2k f2g2k f2ep1a k ep2a (liftSquare @f2 @homD @homE ep1b f1g1g2k g2k ep1a (eps1Nat g2k)) (eps2Nat k)
                                                                                                    ~== compAssocE k ep2a f2ep1a

compEtaNT ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}.
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    GenNatTrans
        (CompAdjEtaTag eta1Tag eta2Tag f1 g1 homD)
        homC
        homC
        IdF
        (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE)
compEtaNT adj1@(MkAdjunction (MkGenNatTrans eta1C _) _ _ _) adj2@(MkAdjunction (MkGenNatTrans eta2C _) _ _ _) =
    MkGenNatTrans
        ( \ @a -> case fObjDict @objC @objD @f1 @homC @homD @a of
            Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objC @objD f1 a) of
                Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj @objD @objE f2 (FObj @objC @objD f1 a)) of
                    Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objC @objD f1 a) of
                        Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                            Dict -> case eta2C @(FObj @objC @objD f1 a) of
                                Reveal e2Fa Refl -> case fMapSpec @objD @objC @g1 @homD @homC e2Fa of
                                    Reveal g1E2Fa Refl -> case eta1C @a of
                                        Reveal e1a Refl -> compSpec @objC @homC g1E2Fa e1a
        )
        (\ @a @b h -> compEtaNat @a @b adj1 adj2 h)

compEpsNT ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}.
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    GenNatTrans
        (CompAdjEpsTag eps1Tag eps2Tag f2 g2 homD)
        homE
        homE
        (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC)
        IdF
compEpsNT adj1@(MkAdjunction _ (MkGenNatTrans eps1C _) _ _) adj2@(MkAdjunction _ (MkGenNatTrans eps2C _) _ _) =
    MkGenNatTrans
        ( \ @e -> case fObjDict @objE @objD @g2 @homE @homD @e of
            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objE @objD g2 e) of
                Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g1 g2 homD) e) of
                    Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objE @objD g2 e) of
                        Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                            Dict -> case eps2C @e of
                                Reveal ep2e Refl -> case eps1C @(FObj @objE @objD g2 e) of
                                    Reveal ep1G2e Refl -> case fMapSpec @objD @objE @f2 @homD @homE ep1G2e of
                                        Reveal f2Ep1 Refl -> compSpec @objE @homE ep2e f2Ep1
        )
        (\ @a @b k -> compEpsNat @a @b adj1 adj2 k)

compZigStep ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (a :: objC).
    (CatObj homC a) =>
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    EqMor
        homE
        (FObj @objD @objE f2 (FObj @objC @objD f1 a))
        (FObj @objD @objE f2 (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)))
        ( CompMor
            homE
            (FObj @objD @objE f2 (FObj @objC @objD f1 a))
            (FObj @objD @objE f2 (FObj @objD @objD (CompF f1 g1 homC) (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a))))
            (FObj @objD @objE f2 (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)))
            (FMap f2 homD homE (FObj @objD @objD (CompF f1 g1 homC) (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a))) (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)) (NtComp eps1Tag homD homD (CompF f1 g1 homC) IdF (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a))))
            (FMap (CompF f2 f1 homD) homC homE a (FObj @objC @objC (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a) (NtComp (CompAdjEtaTag eta1Tag eta2Tag f1 g1 homD) homC homC IdF (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a))
        )
        (FMap f2 homD homE (FObj @objC @objD f1 a) (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)) (NtComp eta2Tag homD homD IdF (CompF g2 f2 homE) (FObj @objC @objD f1 a)))
compZigStep adj1@(MkAdjunction _ (MkGenNatTrans eps1C _) _ _) adj2@(MkAdjunction (MkGenNatTrans eta2C _) _ _ _) =
    case compEtaNT adj1 adj2 of
        MkGenNatTrans cEta _ -> case fObjDict @objC @objD @f1 @homC @homD @a of
            Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objC @objD f1 a) of
                Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj (CompF f2 f1 homD) a) of
                    Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                        Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj @objC @objC (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a) of
                            Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                                Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objD @objD (CompF f1 g1 homC) (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a))) of
                                    Dict -> case cEta @a of
                                        Reveal etaComp Refl -> case eta2C @(FObj @objC @objD f1 a) of
                                            Reveal e2fa Refl -> case eps1C @(FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                                                Reveal ep1g2 Refl -> case fMapSpec @objC @objD @f1 @homC @homD etaComp of
                                                    Reveal f1EtaComp Refl -> case compSpec @objD @homD ep1g2 f1EtaComp of
                                                        Reveal ep1g2_f1Eta Refl ->
                                                            eqSym (fMapComp @objD @objE @f2 @homD @homE ep1g2 f1EtaComp)
                                                                ~== fMapCong @objD @objE @f2 @homD @homE ep1g2_f1Eta e2fa (compZigInner @a adj1 adj2)

compZigTop ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (a :: objC).
    (CatObj homC a) =>
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    EqMor
        homE
        (FObj @objC @objE (CompF f2 f1 homD) a)
        (FObj @objC @objE (CompF f2 f1 homD) a)
        ( CompMor
            homE
            (FObj @objC @objE (CompF f2 f1 homD) a)
            (FObj @objE @objE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) (FObj @objC @objE (CompF f2 f1 homD) a))
            (FObj @objC @objE (CompF f2 f1 homD) a)
            (NtComp (CompAdjEpsTag eps1Tag eps2Tag f2 g2 homD) homE homE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) IdF (FObj @objC @objE (CompF f2 f1 homD) a))
            (FMap (CompF f2 f1 homD) homC homE a (FObj @objC @objC (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a) (NtComp (CompAdjEtaTag eta1Tag eta2Tag f1 g1 homD) homC homC IdF (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a))
        )
        (IdMor homE (FObj @objC @objE (CompF f2 f1 homD) a))
compZigTop adj1@(MkAdjunction _ (MkGenNatTrans eps1C _) _ _) adj2@(MkAdjunction (MkGenNatTrans eta2C _) (MkGenNatTrans eps2C _) zig2 _) =
    case compEtaNT adj1 adj2 of
        MkGenNatTrans cEta _ -> case fObjDict @objC @objD @f1 @homC @homD @a of
            Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objC @objD f1 a) of
                Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj (CompF f2 f1 homD) a) of
                    Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                        Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj @objC @objC (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) a) of
                            Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                                Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objD @objD (CompF f1 g1 homC) (FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a))) of
                                    Dict -> case cEta @a of
                                        Reveal etaComp Refl -> case eta2C @(FObj @objC @objD f1 a) of
                                            Reveal e2fa Refl -> case eps1C @(FObj @objD @objD (CompF g2 f2 homE) (FObj @objC @objD f1 a)) of
                                                Reveal ep1g2 Refl -> case eps2C @(FObj (CompF f2 f1 homD) a) of
                                                    Reveal ep2f2fa Refl -> case fMapSpec @objC @objD @f1 @homC @homD etaComp of
                                                        Reveal f1EtaComp Refl -> case fMapSpec @objD @objE @f2 @homD @homE f1EtaComp of
                                                            Reveal f2f1Eta Refl -> case fMapSpec @objD @objE @f2 @homD @homE ep1g2 of
                                                                Reveal f2ep1g2 Refl -> case compSpec @objE @homE f2ep1g2 f2f1Eta of
                                                                    Reveal midA Refl -> case fMapSpec @objD @objE @f2 @homD @homE e2fa of
                                                                        Reveal f2e2fa Refl ->
                                                                            compAssocE ep2f2fa f2ep1g2 f2f1Eta
                                                                                ~== compCongR ep2f2fa midA f2e2fa (compZigStep @a adj1 adj2)
                                                                                ~== zig2 @(FObj @objC @objD f1 a)

compZagStep ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (e :: objE).
    (CatObj homE e) =>
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    EqMor
        homC
        (FObj @objD @objC g1 (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)))
        (FObj @objD @objC g1 (FObj @objE @objD g2 e))
        ( CompMor
            homC
            (FObj @objD @objC g1 (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)))
            (FObj @objD @objC g1 (FObj @objD @objD (CompF g2 f2 homE) (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e))))
            (FObj @objD @objC g1 (FObj @objE @objD g2 e))
            (FMap (CompF g1 g2 homD) homE homC (FObj @objE @objE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) e) e (NtComp (CompAdjEpsTag eps1Tag eps2Tag f2 g2 homD) homE homE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) IdF e))
            (FMap g1 homD homC (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)) (FObj @objD @objD (CompF g2 f2 homE) (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e))) (NtComp eta2Tag homD homD IdF (CompF g2 f2 homE) (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e))))
        )
        (FMap g1 homD homC (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)) (FObj @objE @objD g2 e) (NtComp eps1Tag homD homD (CompF f1 g1 homC) IdF (FObj @objE @objD g2 e)))
compZagStep adj1@(MkAdjunction _ (MkGenNatTrans eps1C _) _ _) adj2@(MkAdjunction (MkGenNatTrans eta2C _) _ _ _) =
    case compEpsNT adj1 adj2 of
        MkGenNatTrans cEps _ -> case fObjDict @objE @objD @g2 @homE @homD @e of
            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objE @objD g2 e) of
                Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj @objE @objC (CompF g1 g2 homD) e) of
                    Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                        Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj @objE @objE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) e) of
                            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                                Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objD @objD (CompF g2 f2 homE) (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e))) of
                                    Dict -> case cEps @e of
                                        Reveal epsComp Refl -> case eps1C @(FObj @objE @objD g2 e) of
                                            Reveal ep1g2e Refl -> case eta2C @(FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                                                Reveal e2f1g1 Refl -> case fMapSpec @objE @objD @g2 @homE @homD epsComp of
                                                    Reveal g2EpsComp Refl -> case compSpec @objD @homD g2EpsComp e2f1g1 of
                                                        Reveal g2Eps_e2 Refl ->
                                                            eqSym (fMapComp @objD @objC @g1 @homD @homC g2EpsComp e2f1g1)
                                                                ~== fMapCong @objD @objC @g1 @homD @homC g2Eps_e2 ep1g2e (compZagInner @e adj1 adj2)

compZagTop ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (e :: objE).
    (CatObj homE e) =>
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    EqMor
        homC
        (FObj @objE @objC (CompF g1 g2 homD) e)
        (FObj @objE @objC (CompF g1 g2 homD) e)
        ( CompMor
            homC
            (FObj @objE @objC (CompF g1 g2 homD) e)
            (FObj @objC @objC (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) (FObj @objE @objC (CompF g1 g2 homD) e))
            (FObj @objE @objC (CompF g1 g2 homD) e)
            (FMap (CompF g1 g2 homD) homE homC (FObj @objE @objE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) e) e (NtComp (CompAdjEpsTag eps1Tag eps2Tag f2 g2 homD) homE homE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) IdF e))
            (NtComp (CompAdjEtaTag eta1Tag eta2Tag f1 g1 homD) homC homC IdF (CompF (CompF g1 g2 homD) (CompF f2 f1 homD) homE) (FObj @objE @objC (CompF g1 g2 homD) e))
        )
        (IdMor homC (FObj @objE @objC (CompF g1 g2 homD) e))
compZagTop adj1@(MkAdjunction (MkGenNatTrans eta1C _) (MkGenNatTrans eps1C _) _ zag1) adj2@(MkAdjunction (MkGenNatTrans eta2C _) _ _ _) =
    case compEpsNT adj1 adj2 of
        MkGenNatTrans cEps _ -> case fObjDict @objE @objD @g2 @homE @homD @e of
            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objE @objD g2 e) of
                Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj @objE @objC (CompF g1 g2 homD) e) of
                    Dict -> case fObjDict @objD @objE @f2 @homD @homE @(FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                        Dict -> case fObjDict @objE @objD @g2 @homE @homD @(FObj @objE @objE (CompF (CompF f2 f1 homD) (CompF g1 g2 homD) homC) e) of
                            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                                Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj @objD @objD (CompF g2 f2 homE) (FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e))) of
                                    Dict -> case cEps @e of
                                        Reveal epsComp Refl -> case eps1C @(FObj @objE @objD g2 e) of
                                            Reveal ep1g2e Refl -> case eta2C @(FObj @objD @objD (CompF f1 g1 homC) (FObj @objE @objD g2 e)) of
                                                Reveal e2f1g1 Refl -> case eta1C @(FObj @objE @objC (CompF g1 g2 homD) e) of
                                                    Reveal e1g1g2e Refl -> case fMapSpec @objE @objD @g2 @homE @homD epsComp of
                                                        Reveal g2EpsComp Refl -> case fMapSpec @objD @objC @g1 @homD @homC g2EpsComp of
                                                            Reveal g1g2Eps Refl -> case fMapSpec @objD @objC @g1 @homD @homC e2f1g1 of
                                                                Reveal g1e2f1g1 Refl -> case compSpec @objC @homC g1g2Eps g1e2f1g1 of
                                                                    Reveal midC Refl -> case fMapSpec @objD @objC @g1 @homD @homC ep1g2e of
                                                                        Reveal g1ep1g2e Refl ->
                                                                            eqSym (compAssocE g1g2Eps g1e2f1g1 e1g1g2e)
                                                                                ~== compCongL midC g1ep1g2e e1g1g2e (compZagStep @e adj1 adj2)
                                                                                ~== zag1 @(FObj @objE @objD g2 e)

-- | Composition of adjunctions: if @F1 -| G1@ and @F2 -| G2@ then @(F2 . F1) -| (G1 . G2)@.
compAdjunction ::
    forall
        {objC}
        {objD}
        {objE}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {homE :: objE -> objE -> Type}
        {f1 :: Type}
        {g1 :: Type}
        {f2 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}.
    Adjunction homC homD f1 g1 eta1Tag eps1Tag ->
    Adjunction homD homE f2 g2 eta2Tag eps2Tag ->
    Adjunction
        homC
        homE
        (CompF f2 f1 homD)
        (CompF g1 g2 homD)
        (CompAdjEtaTag eta1Tag eta2Tag f1 g1 homD)
        (CompAdjEpsTag eps1Tag eps2Tag f2 g2 homD)
compAdjunction adj1@(MkAdjunction _ _ _ _) adj2@(MkAdjunction _ _ _ _) =
    MkAdjunction
        (compEtaNT adj1 adj2)
        (compEpsNT adj1 adj2)
        (\ @a -> compZigTop @a adj1 adj2)
        (\ @e -> compZagTop @e adj1 adj2)

-- ---------------------------------------------------------------------------
-- Uniqueness of left and right adjoints up to natural isomorphism
-- ---------------------------------------------------------------------------

-- | Natural transformation tag @G1 => G2@ witnessing uniqueness of right adjoints.
data RightAdjIsoTag (eta2Tag :: Type) (eps1Tag :: Type) (f :: Type) (homD :: objD -> objD -> Type)

type instance
    NtComp (RightAdjIsoTag eta2Tag eps1Tag f (homD :: objD -> objD -> Type)) homD (homC :: objC -> objC -> Type) g1 g2 b =
        CompMor
            homC
            (FObj g1 b)
            (FObj (CompF g2 f homD) (FObj g1 b :: objC))
            (FObj g2 b)
            (FMap g2 homD homC (FObj (CompF f g1 homC) b) b (NtComp eps1Tag homD homD (CompF f g1 homC) IdF b))
            (NtComp eta2Tag homC homC IdF (CompF g2 f homD) (FObj g1 b :: objC))

rightAdjMateNT ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f :: Type}
        {g1 :: Type}
        {g2 :: Type}
        {eta2Tag :: Type}
        {eps1Tag :: Type}.
    (GenFunctor f homC homD, GenFunctor g1 homD homC, GenFunctor g2 homD homC) =>
    GenNatTrans eta2Tag homC homC IdF (CompF g2 f homD) ->
    GenNatTrans eps1Tag homD homD (CompF f g1 homC) IdF ->
    GenNatTrans (RightAdjIsoTag eta2Tag eps1Tag f homD) homD homC g1 g2
rightAdjMateNT (MkGenNatTrans eta2C eta2Nat) (MkGenNatTrans eps1C eps1Nat) =
    MkGenNatTrans
        ( \ @b -> case fObjDict @objD @objC @g1 @homD @homC @b of
            Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g1 b) of
                Dict -> case fObjDict @objD @objC @g2 @homD @homC @(FObj (CompF f g1 homC) b) of
                    Dict -> case fObjDict @objD @objC @g2 @homD @homC @b of
                        Dict -> case eps1C @b of
                            Reveal ep1b Refl -> case fMapSpec @objD @objC @g2 @homD @homC ep1b of
                                Reveal g2Ep1b Refl -> case eta2C @(FObj @objD @objC g1 b) of
                                    Reveal e2G1b Refl -> compSpec @objC @homC g2Ep1b e2G1b
        )
        ( \ @a @b k -> case fObjDict @objD @objC @g1 @homD @homC @a of
            Dict -> case fObjDict @objD @objC @g1 @homD @homC @b of
                Dict -> case fObjDict @objD @objC @g2 @homD @homC @a of
                    Dict -> case fObjDict @objD @objC @g2 @homD @homC @b of
                        Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g1 a) of
                            Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g1 b) of
                                Dict -> case fObjDict @objD @objC @g2 @homD @homC @(FObj (CompF f g1 homC) a) of
                                    Dict -> case fObjDict @objD @objC @g2 @homD @homC @(FObj (CompF f g1 homC) b) of
                                        Dict -> case fMapSpec @objD @objC @g1 @homD @homC k of
                                            Reveal g1k Refl -> case fMapSpec @objD @objC @g2 @homD @homC k of
                                                Reveal g2k Refl -> case fMapSpec @objC @objD @f @homC @homD g1k of
                                                    Reveal fg1k Refl -> case fMapSpec @objD @objC @g2 @homD @homC fg1k of
                                                        Reveal g2fg1k Refl -> case eta2C @(FObj @objD @objC g1 a) of
                                                            Reveal e2a Refl -> case eta2C @(FObj @objD @objC g1 b) of
                                                                Reveal e2b Refl -> case eps1C @a of
                                                                    Reveal ep1a Refl -> case eps1C @b of
                                                                        Reveal ep1b Refl -> case fMapSpec @objD @objC @g2 @homD @homC ep1a of
                                                                            Reveal g2ep1a Refl -> case fMapSpec @objD @objC @g2 @homD @homC ep1b of
                                                                                Reveal g2ep1b Refl ->
                                                                                    pasteSquares @homC g2ep1b e2b g1k g2fg1k e2a g2k g2ep1a (eta2Nat g1k) (liftSquare @g2 @homD @homC ep1b fg1k k ep1a (eps1Nat k))
                                                                                        ~== compAssocE g2k g2ep1a e2a
        )

rightAdjRoundTripInner ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f :: Type}
        {g1 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (b :: objD).
    (CatObj homD b) =>
    Adjunction homC homD f g1 eta1Tag eps1Tag ->
    Adjunction homC homD f g2 eta2Tag eps2Tag ->
    EqMor
        homD
        (FObj (CompF f g1 homC) b)
        b
        ( CompMor
            homD
            (FObj (CompF f g1 homC) b)
            (FObj (CompF f g2 homC) b)
            b
            (NtComp eps2Tag homD homD (CompF f g2 homC) IdF b)
            (FMap f homC homD (FObj @objD @objC g1 b) (FObj @objD @objC g2 b) (NtComp (RightAdjIsoTag eta2Tag eps1Tag f homD) homD homC g1 g2 b))
        )
        (NtComp eps1Tag homD homD (CompF f g1 homC) IdF b)
rightAdjRoundTripInner
    (MkAdjunction _ (MkGenNatTrans eps1C _) _ _)
    (MkAdjunction (MkGenNatTrans eta2C _) (MkGenNatTrans eps2C eps2Nat) zig2 _) =
        case fObjDict @objD @objC @g1 @homD @homC @b of
            Dict -> case fObjDict @objD @objC @g2 @homD @homC @b of
                Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g1 b) of
                    Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g2 b) of
                        Dict -> case fObjDict @objD @objC @g2 @homD @homC @(FObj (CompF f g1 homC) b) of
                            Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj (CompF g2 f homD) (FObj @objD @objC g1 b)) of
                                Dict -> case eta2C @(FObj @objD @objC g1 b) of
                                    Reveal e2g1b Refl -> case eps1C @b of
                                        Reveal ep1b Refl -> case eps2C @b of
                                            Reveal ep2b Refl -> case eps2C @(FObj (CompF f g1 homC) b) of
                                                Reveal ep2fg1b Refl -> case fMapSpec @objD @objC @g2 @homD @homC ep1b of
                                                    Reveal g2ep1b Refl -> case compSpec @objC @homC g2ep1b e2g1b of
                                                        Reveal toB Refl -> case fMapSpec @objC @objD @f @homC @homD toB of
                                                            Reveal fToB Refl -> case fMapSpec @objC @objD @f @homC @homD g2ep1b of
                                                                Reveal fg2ep1b Refl -> case fMapSpec @objC @objD @f @homC @homD e2g1b of
                                                                    Reveal fe2g1b Refl -> case compSpec @objD @homD fg2ep1b fe2g1b of
                                                                        Reveal fg2_fe2 Refl -> case compSpec @objD @homD ep2b fg2ep1b of
                                                                            Reveal ep2b_fg2 Refl -> case compSpec @objD @homD ep1b ep2fg1b of
                                                                                Reveal ep1b_ep2fg1 Refl -> case compSpec @objD @homD ep2fg1b fe2g1b of
                                                                                    Reveal ep2fg1_fe2 Refl -> case idSpec @objD @homD @(FObj (CompF f g1 homC) b) of
                                                                                        Reveal idFg1b Refl ->
                                                                                            compCongR ep2b fToB fg2_fe2 (fMapComp @objC @objD @f @homC @homD g2ep1b e2g1b)
                                                                                                ~== eqSym (compAssocE ep2b fg2ep1b fe2g1b)
                                                                                                ~== compCongL ep2b_fg2 ep1b_ep2fg1 fe2g1b (eps2Nat ep1b)
                                                                                                ~== compAssocE ep1b ep2fg1b fe2g1b
                                                                                                ~== compCongR ep1b ep2fg1_fe2 idFg1b (zig2 @(FObj @objD @objC g1 b))
                                                                                                ~== idRightE ep1b

rightAdjRoundTripStep2 ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f :: Type}
        {g1 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (b :: objD).
    (CatObj homD b) =>
    Adjunction homC homD f g1 eta1Tag eps1Tag ->
    Adjunction homC homD f g2 eta2Tag eps2Tag ->
    EqMor
        homC
        (FObj (CompF g1 (CompF f g1 homC) homD) b)
        (FObj @objD @objC g1 b)
        ( CompMor
            homC
            (FObj (CompF g1 (CompF f g1 homC) homD) b)
            (FObj (CompF g1 (CompF f g2 homC) homD) b)
            (FObj @objD @objC g1 b)
            (FMap g1 homD homC (FObj (CompF f g2 homC) b) b (NtComp eps2Tag homD homD (CompF f g2 homC) IdF b))
            (FMap g1 homD homC (FObj (CompF f g1 homC) b) (FObj (CompF f g2 homC) b) (FMap f homC homD (FObj @objD @objC g1 b) (FObj @objD @objC g2 b) (NtComp (RightAdjIsoTag eta2Tag eps1Tag f homD) homD homC g1 g2 b)))
        )
        (FMap g1 homD homC (FObj (CompF f g1 homC) b) b (NtComp eps1Tag homD homD (CompF f g1 homC) IdF b))
rightAdjRoundTripStep2
    adj1@(MkAdjunction _ eps1@(MkGenNatTrans eps1C _) _ _)
    adj2@(MkAdjunction eta2 (MkGenNatTrans eps2C _) _ _) =
        case rightAdjMateNT eta2 eps1 of
            MkGenNatTrans mateC _ -> case fObjDict @objD @objC @g1 @homD @homC @b of
                Dict -> case fObjDict @objD @objC @g2 @homD @homC @b of
                    Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g1 b) of
                        Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g2 b) of
                            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj (CompF f g1 homC) b) of
                                Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj (CompF f g2 homC) b) of
                                    Dict -> case mateC @b of
                                        Reveal toB Refl -> case eps1C @b of
                                            Reveal ep1b Refl -> case eps2C @b of
                                                Reveal ep2b Refl -> case fMapSpec @objC @objD @f @homC @homD toB of
                                                    Reveal fToB Refl -> case compSpec @objD @homD ep2b fToB of
                                                        Reveal ep2b_fToB Refl ->
                                                            eqSym (fMapComp @objD @objC @g1 @homD @homC ep2b fToB)
                                                                ~== fMapCong @objD @objC @g1 @homD @homC ep2b_fToB ep1b (rightAdjRoundTripInner @b adj1 adj2)

rightAdjRoundTrip ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f :: Type}
        {g1 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (b :: objD).
    (CatObj homD b) =>
    Adjunction homC homD f g1 eta1Tag eps1Tag ->
    Adjunction homC homD f g2 eta2Tag eps2Tag ->
    EqMor
        homC
        (FObj @objD @objC g1 b)
        (FObj @objD @objC g1 b)
        ( CompMor
            homC
            (FObj @objD @objC g1 b)
            (FObj @objD @objC g2 b)
            (FObj @objD @objC g1 b)
            (NtComp (RightAdjIsoTag eta1Tag eps2Tag f homD) homD homC g2 g1 b)
            (NtComp (RightAdjIsoTag eta2Tag eps1Tag f homD) homD homC g1 g2 b)
        )
        (IdMor homC (FObj @objD @objC g1 b))
rightAdjRoundTrip
    adj1@(MkAdjunction (MkGenNatTrans eta1C eta1Nat) eps1@(MkGenNatTrans eps1C _) _ zag1)
    adj2@(MkAdjunction eta2 (MkGenNatTrans eps2C _) _ _) =
        case rightAdjMateNT eta2 eps1 of
            MkGenNatTrans mateC _ -> case fObjDict @objD @objC @g1 @homD @homC @b of
                Dict -> case fObjDict @objD @objC @g2 @homD @homC @b of
                    Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g1 b) of
                        Dict -> case fObjDict @objC @objD @f @homC @homD @(FObj @objD @objC g2 b) of
                            Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj (CompF f g1 homC) b) of
                                Dict -> case fObjDict @objD @objC @g1 @homD @homC @(FObj (CompF f g2 homC) b) of
                                    Dict -> case mateC @b of
                                        Reveal toB Refl -> case eta1C @(FObj @objD @objC g1 b) of
                                            Reveal e1g1b Refl -> case eta1C @(FObj @objD @objC g2 b) of
                                                Reveal e1g2b Refl -> case eps1C @b of
                                                    Reveal ep1b Refl -> case eps2C @b of
                                                        Reveal ep2b Refl -> case fMapSpec @objD @objC @g1 @homD @homC ep2b of
                                                            Reveal g1ep2b Refl -> case fMapSpec @objC @objD @f @homC @homD toB of
                                                                Reveal fToB Refl -> case fMapSpec @objD @objC @g1 @homD @homC fToB of
                                                                    Reveal g1fToB Refl -> case compSpec @objC @homC e1g2b toB of
                                                                        Reveal e1g2b_toB Refl -> case compSpec @objC @homC g1fToB e1g1b of
                                                                            Reveal g1fToB_e1 Refl -> case compSpec @objC @homC g1ep2b g1fToB of
                                                                                Reveal g1ep2b_g1fToB Refl -> case fMapSpec @objD @objC @g1 @homD @homC ep1b of
                                                                                    Reveal g1ep1b Refl ->
                                                                                        compAssocE g1ep2b e1g2b toB
                                                                                            ~== compCongR g1ep2b e1g2b_toB g1fToB_e1 (eta1Nat toB)
                                                                                            ~== eqSym (compAssocE g1ep2b g1fToB e1g1b)
                                                                                            ~== compCongL g1ep2b_g1fToB g1ep1b e1g1b (rightAdjRoundTripStep2 @b adj1 adj2)
                                                                                            ~== zag1 @b

-- | Uniqueness of right adjoints: if @F -| G1@ and @F -| G2@ then @G1 ~= G2@ naturally.
rightAdjointUnique ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f :: Type}
        {g1 :: Type}
        {g2 :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}.
    Adjunction homC homD f g1 eta1Tag eps1Tag ->
    Adjunction homC homD f g2 eta2Tag eps2Tag ->
    GenNatIso
        (RightAdjIsoTag eta2Tag eps1Tag f homD)
        (RightAdjIsoTag eta1Tag eps2Tag f homD)
        homD
        homC
        g1
        g2
rightAdjointUnique adj1@(MkAdjunction eta1 eps1 _ _) adj2@(MkAdjunction eta2 eps2 _ _) =
    MkGenNatIso
        (rightAdjMateNT eta2 eps1)
        (rightAdjMateNT eta1 eps2)
        ( \ @b ->
            MkIsGenCatIso
                (rightAdjRoundTrip @b adj1 adj2)
                (rightAdjRoundTrip @b adj2 adj1)
        )

-- | Natural transformation tag @F1 => F2@ witnessing uniqueness of left adjoints.
data LeftAdjIsoTag (eps1Tag :: Type) (eta2Tag :: Type) (g :: Type) (homC :: objC -> objC -> Type)

type instance
    NtComp (LeftAdjIsoTag eps1Tag eta2Tag g (homC :: objC -> objC -> Type)) homC (homD :: objD -> objD -> Type) f1 f2 a =
        CompMor
            homD
            (FObj f1 a)
            (FObj (CompF f1 g homC) (FObj f2 a :: objD))
            (FObj f2 a)
            (NtComp eps1Tag homD homD (CompF f1 g homC) IdF (FObj f2 a :: objD))
            (FMap f1 homC homD a (FObj (CompF g f2 homD) a) (NtComp eta2Tag homC homC IdF (CompF g f2 homD) a))

leftAdjMateNT ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f1 :: Type}
        {f2 :: Type}
        {g :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}.
    (GenFunctor f1 homC homD, GenFunctor f2 homC homD, GenFunctor g homD homC) =>
    GenNatTrans eps1Tag homD homD (CompF f1 g homC) IdF ->
    GenNatTrans eta2Tag homC homC IdF (CompF g f2 homD) ->
    GenNatTrans (LeftAdjIsoTag eps1Tag eta2Tag g homC) homC homD f1 f2
leftAdjMateNT (MkGenNatTrans eps1C eps1Nat) (MkGenNatTrans eta2C eta2Nat) =
    MkGenNatTrans
        ( \ @a -> case fObjDict @objC @objD @f1 @homC @homD @a of
            Dict -> case fObjDict @objC @objD @f2 @homC @homD @a of
                Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f2 a) of
                    Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g f2 homD) a) of
                        Dict -> case eps1C @(FObj @objC @objD f2 a) of
                            Reveal ep1F2a Refl -> case eta2C @a of
                                Reveal e2a Refl -> case fMapSpec @objC @objD @f1 @homC @homD e2a of
                                    Reveal f1E2a Refl -> compSpec @objD @homD ep1F2a f1E2a
        )
        ( \ @a @b h -> case fObjDict @objC @objD @f1 @homC @homD @a of
            Dict -> case fObjDict @objC @objD @f1 @homC @homD @b of
                Dict -> case fObjDict @objC @objD @f2 @homC @homD @a of
                    Dict -> case fObjDict @objC @objD @f2 @homC @homD @b of
                        Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f2 a) of
                            Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f2 b) of
                                Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g f2 homD) a) of
                                    Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g f2 homD) b) of
                                        Dict -> case fMapSpec @objC @objD @f1 @homC @homD h of
                                            Reveal f1h Refl -> case fMapSpec @objC @objD @f2 @homC @homD h of
                                                Reveal f2h Refl -> case fMapSpec @objD @objC @g @homD @homC f2h of
                                                    Reveal gf2h Refl -> case fMapSpec @objC @objD @f1 @homC @homD gf2h of
                                                        Reveal f1gf2h Refl -> case eps1C @(FObj @objC @objD f2 a) of
                                                            Reveal ep1a Refl -> case eps1C @(FObj @objC @objD f2 b) of
                                                                Reveal ep1b Refl -> case eta2C @a of
                                                                    Reveal e2a Refl -> case eta2C @b of
                                                                        Reveal e2b Refl -> case fMapSpec @objC @objD @f1 @homC @homD e2a of
                                                                            Reveal f1e2a Refl -> case fMapSpec @objC @objD @f1 @homC @homD e2b of
                                                                                Reveal f1e2b Refl ->
                                                                                    pasteSquares @homD ep1b f1e2b f1h f1gf2h f1e2a f2h ep1a (liftSquare @f1 @homC @homD e2b h gf2h e2a (eta2Nat h)) (eps1Nat f2h)
                                                                                        ~== compAssocE f2h ep1a f1e2a
        )

leftAdjRoundTripInner ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f1 :: Type}
        {f2 :: Type}
        {g :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (a :: objC).
    (CatObj homC a) =>
    Adjunction homC homD f1 g eta1Tag eps1Tag ->
    Adjunction homC homD f2 g eta2Tag eps2Tag ->
    EqMor
        homC
        a
        (FObj (CompF g f1 homD) a)
        ( CompMor
            homC
            a
            (FObj (CompF g f2 homD) a)
            (FObj (CompF g f1 homD) a)
            (FMap g homD homC (FObj @objC @objD f2 a) (FObj @objC @objD f1 a) (NtComp (LeftAdjIsoTag eps2Tag eta1Tag g homC) homC homD f2 f1 a))
            (NtComp eta2Tag homC homC IdF (CompF g f2 homD) a)
        )
        (NtComp eta1Tag homC homC IdF (CompF g f1 homD) a)
leftAdjRoundTripInner
    (MkAdjunction (MkGenNatTrans eta1C _) _ _ _)
    (MkAdjunction (MkGenNatTrans eta2C eta2Nat) (MkGenNatTrans eps2C _) _ zag2) =
        case fObjDict @objC @objD @f1 @homC @homD @a of
            Dict -> case fObjDict @objC @objD @f2 @homC @homD @a of
                Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f1 a) of
                    Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f2 a) of
                        Dict -> case fObjDict @objC @objD @f2 @homC @homD @(FObj (CompF g f1 homD) a) of
                            Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj (CompF f2 g homC) (FObj @objC @objD f1 a)) of
                                Dict -> case eta1C @a of
                                    Reveal e1a Refl -> case eta2C @a of
                                        Reveal e2a Refl -> case eta2C @(FObj (CompF g f1 homD) a) of
                                            Reveal e2gf1a Refl -> case eps2C @(FObj @objC @objD f1 a) of
                                                Reveal ep2f1a Refl -> case fMapSpec @objC @objD @f2 @homC @homD e1a of
                                                    Reveal f2e1a Refl -> case compSpec @objD @homD ep2f1a f2e1a of
                                                        Reveal fromA Refl -> case fMapSpec @objD @objC @g @homD @homC fromA of
                                                            Reveal gFromA Refl -> case fMapSpec @objD @objC @g @homD @homC ep2f1a of
                                                                Reveal gep2f1a Refl -> case fMapSpec @objD @objC @g @homD @homC f2e1a of
                                                                    Reveal gf2e1a Refl -> case compSpec @objC @homC gep2f1a gf2e1a of
                                                                        Reveal gep2_gf2 Refl -> case compSpec @objC @homC gf2e1a e2a of
                                                                            Reveal gf2_e2a Refl -> case compSpec @objC @homC e2gf1a e1a of
                                                                                Reveal e2gf1_e1a Refl -> case compSpec @objC @homC gep2f1a e2gf1a of
                                                                                    Reveal gep2_e2gf1 Refl -> case idSpec @objC @homC @(FObj (CompF g f1 homD) a) of
                                                                                        Reveal idGf1a Refl ->
                                                                                            compCongL gFromA gep2_gf2 e2a (fMapComp @objD @objC @g @homD @homC ep2f1a f2e1a)
                                                                                                ~== compAssocE gep2f1a gf2e1a e2a
                                                                                                ~== compCongR gep2f1a gf2_e2a e2gf1_e1a (eqSym (eta2Nat e1a))
                                                                                                ~== eqSym (compAssocE gep2f1a e2gf1a e1a)
                                                                                                ~== compCongL gep2_e2gf1 idGf1a e1a (zag2 @(FObj @objC @objD f1 a))
                                                                                                ~== idLeftE e1a

leftAdjRoundTripStep2 ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f1 :: Type}
        {f2 :: Type}
        {g :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (a :: objC).
    (CatObj homC a) =>
    Adjunction homC homD f1 g eta1Tag eps1Tag ->
    Adjunction homC homD f2 g eta2Tag eps2Tag ->
    EqMor
        homD
        (FObj @objC @objD f1 a)
        (FObj (CompF f1 (CompF g f1 homD) homC) a)
        ( CompMor
            homD
            (FObj @objC @objD f1 a)
            (FObj (CompF f1 (CompF g f2 homD) homC) a)
            (FObj (CompF f1 (CompF g f1 homD) homC) a)
            (FMap f1 homC homD (FObj (CompF g f2 homD) a) (FObj (CompF g f1 homD) a) (FMap g homD homC (FObj @objC @objD f2 a) (FObj @objC @objD f1 a) (NtComp (LeftAdjIsoTag eps2Tag eta1Tag g homC) homC homD f2 f1 a)))
            (FMap f1 homC homD a (FObj (CompF g f2 homD) a) (NtComp eta2Tag homC homC IdF (CompF g f2 homD) a))
        )
        (FMap f1 homC homD a (FObj (CompF g f1 homD) a) (NtComp eta1Tag homC homC IdF (CompF g f1 homD) a))
leftAdjRoundTripStep2
    adj1@(MkAdjunction eta1@(MkGenNatTrans eta1C _) _ _ _)
    adj2@(MkAdjunction (MkGenNatTrans eta2C _) eps2 _ _) =
        case leftAdjMateNT eps2 eta1 of
            MkGenNatTrans mateC _ -> case fObjDict @objC @objD @f1 @homC @homD @a of
                Dict -> case fObjDict @objC @objD @f2 @homC @homD @a of
                    Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f1 a) of
                        Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f2 a) of
                            Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g f1 homD) a) of
                                Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g f2 homD) a) of
                                    Dict -> case mateC @a of
                                        Reveal fromA Refl -> case eta1C @a of
                                            Reveal e1a Refl -> case eta2C @a of
                                                Reveal e2a Refl -> case fMapSpec @objD @objC @g @homD @homC fromA of
                                                    Reveal gFromA Refl -> case compSpec @objC @homC gFromA e2a of
                                                        Reveal gFromA_e2a Refl ->
                                                            eqSym (fMapComp @objC @objD @f1 @homC @homD gFromA e2a)
                                                                ~== fMapCong @objC @objD @f1 @homC @homD gFromA_e2a e1a (leftAdjRoundTripInner @a adj1 adj2)

leftAdjRoundTrip ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f1 :: Type}
        {f2 :: Type}
        {g :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}
        (a :: objC).
    (CatObj homC a) =>
    Adjunction homC homD f1 g eta1Tag eps1Tag ->
    Adjunction homC homD f2 g eta2Tag eps2Tag ->
    EqMor
        homD
        (FObj @objC @objD f1 a)
        (FObj @objC @objD f1 a)
        ( CompMor
            homD
            (FObj @objC @objD f1 a)
            (FObj @objC @objD f2 a)
            (FObj @objC @objD f1 a)
            (NtComp (LeftAdjIsoTag eps2Tag eta1Tag g homC) homC homD f2 f1 a)
            (NtComp (LeftAdjIsoTag eps1Tag eta2Tag g homC) homC homD f1 f2 a)
        )
        (IdMor homD (FObj @objC @objD f1 a))
leftAdjRoundTrip
    adj1@(MkAdjunction eta1@(MkGenNatTrans eta1C _) (MkGenNatTrans eps1C eps1Nat) zig1 _)
    adj2@(MkAdjunction (MkGenNatTrans eta2C _) eps2 _ _) =
        case leftAdjMateNT eps2 eta1 of
            MkGenNatTrans mateC _ -> case fObjDict @objC @objD @f1 @homC @homD @a of
                Dict -> case fObjDict @objC @objD @f2 @homC @homD @a of
                    Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f1 a) of
                        Dict -> case fObjDict @objD @objC @g @homD @homC @(FObj @objC @objD f2 a) of
                            Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g f1 homD) a) of
                                Dict -> case fObjDict @objC @objD @f1 @homC @homD @(FObj (CompF g f2 homD) a) of
                                    Dict -> case mateC @a of
                                        Reveal fromA Refl -> case eta1C @a of
                                            Reveal e1a Refl -> case eta2C @a of
                                                Reveal e2a Refl -> case eps1C @(FObj @objC @objD f1 a) of
                                                    Reveal ep1f1a Refl -> case eps1C @(FObj @objC @objD f2 a) of
                                                        Reveal ep1f2a Refl -> case fMapSpec @objC @objD @f1 @homC @homD e2a of
                                                            Reveal f1e2a Refl -> case fMapSpec @objD @objC @g @homD @homC fromA of
                                                                Reveal gFromA Refl -> case fMapSpec @objC @objD @f1 @homC @homD gFromA of
                                                                    Reveal f1gFromA Refl -> case compSpec @objD @homD fromA ep1f2a of
                                                                        Reveal fromA_ep1f2a Refl -> case compSpec @objD @homD ep1f1a f1gFromA of
                                                                            Reveal ep1f1a_f1gFromA Refl -> case compSpec @objD @homD f1gFromA f1e2a of
                                                                                Reveal f1gFromA_f1e2a Refl -> case fMapSpec @objC @objD @f1 @homC @homD e1a of
                                                                                    Reveal f1e1a Refl ->
                                                                                        eqSym (compAssocE fromA ep1f2a f1e2a)
                                                                                            ~== compCongL fromA_ep1f2a ep1f1a_f1gFromA f1e2a (eqSym (eps1Nat fromA))
                                                                                            ~== compAssocE ep1f1a f1gFromA f1e2a
                                                                                            ~== compCongR ep1f1a f1gFromA_f1e2a f1e1a (leftAdjRoundTripStep2 @a adj1 adj2)
                                                                                            ~== zig1 @a

-- | Uniqueness of left adjoints: if @F1 -| G@ and @F2 -| G@ then @F1 ~= F2@ naturally.
leftAdjointUnique ::
    forall
        {objC}
        {objD}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f1 :: Type}
        {f2 :: Type}
        {g :: Type}
        {eta1Tag :: Type}
        {eps1Tag :: Type}
        {eta2Tag :: Type}
        {eps2Tag :: Type}.
    Adjunction homC homD f1 g eta1Tag eps1Tag ->
    Adjunction homC homD f2 g eta2Tag eps2Tag ->
    GenNatIso
        (LeftAdjIsoTag eps1Tag eta2Tag g homC)
        (LeftAdjIsoTag eps2Tag eta1Tag g homC)
        homC
        homD
        f1
        f2
leftAdjointUnique adj1@(MkAdjunction eta1 eps1 _ _) adj2@(MkAdjunction eta2 eps2 _ _) =
    MkGenNatIso
        (leftAdjMateNT eps1 eta2)
        (leftAdjMateNT eps2 eta1)
        ( \ @a ->
            MkIsGenCatIso
                (leftAdjRoundTrip @a adj1 adj2)
                (leftAdjRoundTrip @a adj2 adj1)
        )

-- ---------------------------------------------------------------------------
-- Concrete verified adjunction 1: Setoid Currying (d × -) -| (d => -)
-- ---------------------------------------------------------------------------

-- | Unit natural transformation tag @a -> (d => (d × a))@ for setoid currying.
data CurryUnitNT (d :: Type)

-- | Counit natural transformation tag @(d × (d => a)) -> a@ for setoid currying.
data CurryCounitNT (d :: Type)

type instance
    NtComp (CurryUnitNT d) SetoidHom SetoidHom IdF (CompF (SetoidExpF d) (SetoidProdF d) SetoidHom) a =
        SetoidCurryUnit :: SetoidHom a (ExpSetoid d (ProdSetoid (DiscreteSetoid d) a))

type instance
    NtComp (CurryCounitNT d) SetoidHom SetoidHom (CompF (SetoidProdF d) (SetoidExpF d) SetoidHom) IdF a =
        SetoidCurryCounit :: SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) a

curryCounitNatGo ::
    forall (d :: Type) {a :: Type} {b :: Type}.
    (IsSetoid a, IsSetoid b) =>
    foreach (m :: SetoidHom a b) ->
    foreach (p :: (d, SetoidFun d a)) ->
    EqS
        b
        (ApplySH (SetoidComp (SetoidCurryCounit :: SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d b)) b) (SetoidPairMap (SetoidId @(DiscreteSetoid d)) (SetoidExpPost m))) p)
        (ApplySH (SetoidComp m (SetoidCurryCounit :: SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) a)) p)
curryCounitNatGo _ (_, _) = sRefl

curryZigGo ::
    forall (d :: Type) (a :: Type).
    (IsSetoid a) =>
    foreach (p :: (d, SCarrier a)) ->
    EqS
        (ProdSetoid (DiscreteSetoid d) a)
        (ApplySH (SetoidComp (SetoidCurryCounit :: SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d (ProdSetoid (DiscreteSetoid d) a))) (ProdSetoid (DiscreteSetoid d) a)) (SetoidPairMap (SetoidId @(DiscreteSetoid d)) SetoidCurryUnit)) p)
        p
curryZigGo (_, _) = sRefl

curryZagGo ::
    forall (d :: Type) (a :: Type).
    (IsSetoid a) =>
    foreach (k :: SetoidFun d a) ->
    EqS
        (ExpSetoid d a)
        (ApplySH (SetoidComp (SetoidExpPost (SetoidCurryCounit :: SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) a)) SetoidCurryUnit) k)
        k
curryZagGo _ = MkEqS (MkSetoidFunEq (\_ -> sRefl))

-- | Verified setoid currying adjunction @(DiscreteSetoid d × -) -| (ExpSetoid d -)@.
curryAdjunction ::
    forall (d :: Type).
    Adjunction SetoidHom SetoidHom (SetoidProdF d) (SetoidExpF d) (CurryUnitNT d) (CurryCounitNT d)
curryAdjunction =
    MkAdjunction
        ( MkGenNatTrans
            (\ @_ -> Reveal SetoidCurryUnit Refl)
            (\ @_ @b _ -> MkEqMor (MkSetoidHomEq (\_ -> MkEqS (MkSetoidFunEq (\_ -> sRefl @(ProdSetoid (DiscreteSetoid d) b))))))
        )
        ( MkGenNatTrans
            (\ @_ -> Reveal SetoidCurryCounit Refl)
            (\ @_ @_ m -> MkEqMor (MkSetoidHomEq (curryCounitNatGo @d m)))
        )
        (\ @a -> MkEqMor (MkSetoidHomEq (curryZigGo @d @a)))
        (\ @a -> MkEqMor (MkSetoidHomEq (curryZagGo @d @a)))

-- ---------------------------------------------------------------------------
-- Concrete verified adjunction 2: Peano Galois connection (minus - k) -| (plus k)
-- ---------------------------------------------------------------------------

-- | Singleton Peano natural number carrying a runtime copy of @n@.
data SingNat (n :: Nat) where
    SZero :: SingNat Zero
    SSucc :: SingNat n -> SingNat (Succ n)

-- | Compute the canonical 'SingNat' singleton for a type-level 'Nat'.
type SingNatTy :: forall (n :: Nat) -> SingNat n
type family SingNatTy n where
    SingNatTy Zero = SZero
    SingNatTy (Succ n) = SSucc (SingNatTy n)

-- | Runtime witness of 'SingNatTy'.
singNatSpec :: foreach (n :: Nat) -> Inspect (SingNatTy n)
singNatSpec Zero = Reveal SZero Refl
singNatSpec (Succ n) = case singNatSpec n of
    Reveal sn Refl -> Reveal (SSucc sn) Refl

-- | Extract a 'KnownPeano' dictionary from a 'SingNat' singleton.
singNatToKnown :: forall {n :: Nat}. SingNat n -> Dict (KnownPeano n)
singNatToKnown SZero = Dict
singNatToKnown (SSucc sn) = case singNatToKnown sn of
    Dict -> Dict

-- | Preorder category of known Peano naturals ordered by 'LE'.
data NatLECat (m :: Nat) (n :: Nat) = MkNatLECat (SingNat m) (SingNat n) (PreorderMor LE m n)

-- | Project the domain singleton from 'NatLECat'.
type family NatLEDom (p :: NatLECat m n) :: SingNat m where
    NatLEDom (MkNatLECat sm _ _) = sm

-- | Project the codomain singleton from 'NatLECat'.
type family NatLECod (p :: NatLECat m n) :: SingNat n where
    NatLECod (MkNatLECat _ sn _) = sn

-- | Project the underlying 'PreorderMor' from 'NatLECat'.
type family UnNatLE (p :: NatLECat m n) :: PreorderMor LE m n where
    UnNatLE (MkNatLECat _ _ p) = p

type instance CatObj NatLECat n = KnownPeano n
type instance MorEq NatLECat m n p q = ThinEq p q
type instance IdMor NatLECat n = MkNatLECat (SingNatTy n) (SingNatTy n) PreId
type instance CompMor NatLECat m n p g f = MkNatLECat (NatLEDom f) (NatLECod g) (compPreorder (UnNatLE g) (UnNatLE f))

natLECompSpec ::
    forall {m :: Nat} {n :: Nat} {p :: Nat}.
    foreach (g :: NatLECat n p) ->
    foreach (f :: NatLECat m n) ->
    Inspect (CompMor NatLECat m n p g f)
natLECompSpec (MkNatLECat _ sp g) (MkNatLECat sm _ f) = Reveal (MkNatLECat sm sp (compPreorder g f)) Refl

instance GenCat NatLECat where
    idSpec @n = case peanoSpec @n of
        Reveal nv Refl -> case singNatSpec nv of
            Reveal sn Refl -> Reveal (MkNatLECat sn sn PreId) Refl
    compSpec = natLECompSpec
    eqRefl = MkEqMor MkThinEq
    eqSym (MkEqMor MkThinEq) = MkEqMor MkThinEq
    eqTrans (MkEqMor MkThinEq) (MkEqMor MkThinEq) = MkEqMor MkThinEq
    compCong _ _ _ _ (MkEqMor MkThinEq) (MkEqMor MkThinEq) = MkEqMor MkThinEq
    idLeftE _ = MkEqMor MkThinEq
    idRightE _ = MkEqMor MkThinEq
    compAssocE _ _ _ = MkEqMor MkThinEq

instance PropagatesObj NatLECat where
    domObj (MkNatLECat sm _ _) = singNatToKnown sm
    codObj (MkNatLECat _ sn _) = singNatToKnown sn

-- | Truncated Peano subtraction (monus): @minusNat n k = max(0, n - k)@.
minusNat :: Nat -> Nat -> Nat
minusNat n Zero = n
minusNat Zero (Succ _) = Zero
minusNat (Succ n) (Succ k) = minusNat n k

knownPeanoPlus ::
    forall (k :: Nat) (n :: Nat).
    (KnownPeano k, KnownPeano n) =>
    Dict (KnownPeano (plus k n))
knownPeanoPlus = case peanoSpec @k of
    Reveal kv Refl -> go kv (Dict :: Dict (KnownPeano n))
  where
    go ::
        forall {a :: Nat}.
        foreach (x :: Nat) ->
        Dict (KnownPeano a) ->
        Dict (KnownPeano (plus x a))
    go Zero d = d
    go (Succ x) d = case go x d of
        Dict -> Dict

knownPeanoMinus ::
    forall (n :: Nat) (k :: Nat).
    (KnownPeano n, KnownPeano k) =>
    Dict (KnownPeano (minusNat n k))
knownPeanoMinus = case peanoSpec @n of
    Reveal nv Refl -> case peanoSpec @k of
        Reveal kv Refl -> go nv kv
  where
    go ::
        foreach (x :: Nat) ->
        foreach (y :: Nat) ->
        Dict (KnownPeano (minusNat x y))
    go x Zero = goKnown x
    go Zero (Succ _) = Dict
    go (Succ x) (Succ y) = go x y

    goKnown :: foreach (x :: Nat) -> Dict (KnownPeano x)
    goKnown Zero = Dict
    goKnown (Succ x) = case goKnown x of
        Dict -> Dict

-- | Monotone addition functor @plus k@ on 'NatLECat'.
data NatPlusLEF (k :: Nat)

type PlusLE :: forall {m :: Nat} {n :: Nat}. forall (k :: Nat) -> LE m n -> LE (plus k m) (plus k n)
type family PlusLE k mn where
    PlusLE Zero mn = mn
    PlusLE (Succ k) mn = LESucc (PlusLE k mn)

type PlusPre :: forall {m :: Nat} {n :: Nat}. forall (k :: Nat) -> PreorderMor LE m n -> PreorderMor LE (plus k m) (plus k n)
type family PlusPre k p where
    PlusPre _ PreId = PreId
    PlusPre k (PreStep mn) = PreStep (PlusLE k mn)

type instance FObj (NatPlusLEF k) n = plus k n
type instance FMap (NatPlusLEF k) NatLECat NatLECat m n p = MkNatLECat (SingNatTy (plus k m)) (SingNatTy (plus k n)) (PlusPre k (UnNatLE p))
type instance FunctorExtra (NatPlusLEF k) NatLECat NatLECat = KnownPeano k

plusLESpec ::
    forall {m :: Nat} {n :: Nat}.
    foreach (k :: Nat) ->
    foreach (mn :: LE m n) ->
    Inspect (PlusLE k mn)
plusLESpec Zero mn = Reveal mn Refl
plusLESpec (Succ k) mn = case plusLESpec k mn of
    Reveal r Refl -> Reveal (LESucc r) Refl

revealPreId :: forall {r :: Nat -> Nat -> Type} {x :: Nat}. Inspect (PreId :: PreorderMor r x x)
revealPreId = Reveal PreId Refl

revealLEZero :: forall {n :: Nat}. Inspect (LEZero :: LE Zero n)
revealLEZero = Reveal LEZero Refl

plusPreSpec ::
    forall {m :: Nat} {n :: Nat}.
    foreach (k :: Nat) ->
    foreach (p :: PreorderMor LE m n) ->
    Inspect (PlusPre k p)
plusPreSpec _ PreId = revealPreId
plusPreSpec k (PreStep mn) = case plusLESpec k mn of
    Reveal r Refl -> Reveal (PreStep r) Refl

plusNatLESpec ::
    forall (k :: Nat) {m :: Nat} {n :: Nat}.
    (KnownPeano k, KnownPeano m, KnownPeano n) =>
    foreach (p :: NatLECat m n) ->
    Inspect (MkNatLECat (SingNatTy (plus k m)) (SingNatTy (plus k n)) (PlusPre k (UnNatLE p)))
plusNatLESpec (MkNatLECat _ _ p) = case peanoSpec @k of
    Reveal kv Refl -> case knownPeanoPlus @k @m of
        Dict -> case knownPeanoPlus @k @n of
            Dict -> case peanoSpec @(plus k m) of
                Reveal kmv Refl -> case peanoSpec @(plus k n) of
                    Reveal knv Refl -> case singNatSpec kmv of
                        Reveal skm Refl -> case singNatSpec knv of
                            Reveal skn Refl -> case plusPreSpec kv p of
                                Reveal r Refl -> Reveal (MkNatLECat skm skn r) Refl

instance (KnownPeano k) => GenFunctor (NatPlusLEF k) NatLECat NatLECat where
    fExtraDict = Dict
    fObjDict @n = knownPeanoPlus @k @n
    fMapSpec = plusNatLESpec @k
    fMapCong _ _ _ = MkEqMor MkThinEq
    fMapId = MkEqMor MkThinEq
    fMapComp _ _ = MkEqMor MkThinEq

-- | Monotone subtraction functor @minusNat - k@ on 'NatLECat'.
data NatMinusLEF (k :: Nat)

type MinusLE :: forall {m :: Nat} {n :: Nat}. forall (k :: Nat) -> LE m n -> LE (minusNat m k) (minusNat n k)
type family MinusLE k mn where
    MinusLE Zero mn = mn
    MinusLE (Succ _) LEZero = LEZero
    MinusLE (Succ k) (LESucc mn) = MinusLE k mn

type MinusPre :: forall {m :: Nat} {n :: Nat}. forall (k :: Nat) -> PreorderMor LE m n -> PreorderMor LE (minusNat m k) (minusNat n k)
type family MinusPre k p where
    MinusPre _ PreId = PreId
    MinusPre k (PreStep mn) = PreStep (MinusLE k mn)

type instance FObj (NatMinusLEF k) n = minusNat n k
type instance FMap (NatMinusLEF k) NatLECat NatLECat m n p = MkNatLECat (SingNatTy (minusNat m k)) (SingNatTy (minusNat n k)) (MinusPre k (UnNatLE p))
type instance FunctorExtra (NatMinusLEF k) NatLECat NatLECat = KnownPeano k

minusLESuccSpec ::
    forall {m :: Nat} {n :: Nat}.
    foreach (k :: Nat) ->
    foreach (mn :: LE m n) ->
    Inspect (MinusLE (Succ k) mn)
minusLESuccSpec _ LEZero = revealLEZero
minusLESuccSpec k (LESucc mn) = minusLESpec k mn

minusLESpec ::
    forall {m :: Nat} {n :: Nat}.
    foreach (k :: Nat) ->
    foreach (mn :: LE m n) ->
    Inspect (MinusLE k mn)
minusLESpec Zero mn = Reveal mn Refl
minusLESpec (Succ k) mn = minusLESuccSpec k mn

minusPreSpec ::
    forall {m :: Nat} {n :: Nat}.
    foreach (k :: Nat) ->
    foreach (p :: PreorderMor LE m n) ->
    Inspect (MinusPre k p)
minusPreSpec _ PreId = revealPreId
minusPreSpec k (PreStep mn) = case minusLESpec k mn of
    Reveal r Refl -> Reveal (PreStep r) Refl

minusNatLESpec ::
    forall (k :: Nat) {m :: Nat} {n :: Nat}.
    (KnownPeano k, KnownPeano m, KnownPeano n) =>
    foreach (p :: NatLECat m n) ->
    Inspect (MkNatLECat (SingNatTy (minusNat m k)) (SingNatTy (minusNat n k)) (MinusPre k (UnNatLE p)))
minusNatLESpec (MkNatLECat _ _ p) = case peanoSpec @k of
    Reveal kv Refl -> case knownPeanoMinus @m @k of
        Dict -> case knownPeanoMinus @n @k of
            Dict -> case peanoSpec @(minusNat m k) of
                Reveal mkv Refl -> case peanoSpec @(minusNat n k) of
                    Reveal nkv Refl -> case singNatSpec mkv of
                        Reveal smk Refl -> case singNatSpec nkv of
                            Reveal snk Refl -> case minusPreSpec kv p of
                                Reveal r Refl -> Reveal (MkNatLECat smk snk r) Refl

instance (KnownPeano k) => GenFunctor (NatMinusLEF k) NatLECat NatLECat where
    fExtraDict = Dict
    fObjDict @n = knownPeanoMinus @n @k
    fMapSpec = minusNatLESpec @k
    fMapCong _ _ _ = MkEqMor MkThinEq
    fMapId = MkEqMor MkThinEq
    fMapComp _ _ = MkEqMor MkThinEq

-- | Type-level proof of @m <= plus k (minusNat m k)@ (unit of the Galois connection).
type GaloisUnitLE :: forall (k :: Nat) -> forall (m :: Nat) -> LE m (plus k (minusNat m k))
type family GaloisUnitLE k m where
    GaloisUnitLE Zero Zero = LEZero
    GaloisUnitLE Zero (Succ m) = LESucc (GaloisUnitLE Zero m)
    GaloisUnitLE (Succ _) Zero = LEZero
    GaloisUnitLE (Succ k) (Succ m) = LESucc (GaloisUnitLE k m)

galoisUnitZeroSpec :: foreach (m :: Nat) -> Inspect (GaloisUnitLE Zero m)
galoisUnitZeroSpec Zero = Reveal LEZero Refl
galoisUnitZeroSpec (Succ m) = case galoisUnitZeroSpec m of
    Reveal r Refl -> Reveal (LESucc r) Refl

galoisUnitSuccSpec :: foreach (k :: Nat) -> foreach (m :: Nat) -> Inspect (GaloisUnitLE (Succ k) m)
galoisUnitSuccSpec _ Zero = Reveal LEZero Refl
galoisUnitSuccSpec k (Succ m) = case galoisUnitLESpec k m of
    Reveal r Refl -> Reveal (LESucc r) Refl

galoisUnitLESpec ::
    foreach (k :: Nat) ->
    foreach (m :: Nat) ->
    Inspect (GaloisUnitLE k m)
galoisUnitLESpec Zero m = galoisUnitZeroSpec m
galoisUnitLESpec (Succ k) m = galoisUnitSuccSpec k m

-- | Type-level proof of @minusNat (plus k n) k <= n@ (counit of the Galois connection).
type GaloisCounitLE :: forall (k :: Nat) -> forall (n :: Nat) -> LE (minusNat (plus k n) k) n
type family GaloisCounitLE k n where
    GaloisCounitLE Zero Zero = LEZero
    GaloisCounitLE Zero (Succ n) = LESucc (GaloisCounitLE Zero n)
    GaloisCounitLE (Succ k) n = GaloisCounitLE k n

galoisCounitZeroSpec :: foreach (n :: Nat) -> Inspect (GaloisCounitLE Zero n)
galoisCounitZeroSpec Zero = Reveal LEZero Refl
galoisCounitZeroSpec (Succ n) = case galoisCounitZeroSpec n of
    Reveal r Refl -> Reveal (LESucc r) Refl

galoisCounitLESpec ::
    foreach (k :: Nat) ->
    foreach (n :: Nat) ->
    Inspect (GaloisCounitLE k n)
galoisCounitLESpec Zero n = galoisCounitZeroSpec n
galoisCounitLESpec (Succ k) n = galoisCounitLESpec k n

-- | Unit natural transformation tag @m <= plus k (minusNat m k)@.
data GaloisUnitNT (k :: Nat)

-- | Counit natural transformation tag @minusNat (plus k n) k <= n@.
data GaloisCounitNT (k :: Nat)

type instance
    NtComp (GaloisUnitNT k) NatLECat NatLECat IdF (CompF (NatPlusLEF k) (NatMinusLEF k) NatLECat) m =
        MkNatLECat (SingNatTy m) (SingNatTy (plus k (minusNat m k))) (PreStep (GaloisUnitLE k m))

type instance
    NtComp (GaloisCounitNT k) NatLECat NatLECat (CompF (NatMinusLEF k) (NatPlusLEF k) NatLECat) IdF n =
        MkNatLECat (SingNatTy (minusNat (plus k n) k)) (SingNatTy n) (PreStep (GaloisCounitLE k n))

-- | Verified Galois connection @(minusNat - k) -| (plus k)@ on Peano naturals.
minusPlusGalois ::
    forall (k :: Nat).
    (KnownPeano k) =>
    Adjunction NatLECat NatLECat (NatMinusLEF k) (NatPlusLEF k) (GaloisUnitNT k) (GaloisCounitNT k)
minusPlusGalois =
    MkAdjunction
        ( MkGenNatTrans
            ( \ @m -> case peanoSpec @k of
                Reveal kv Refl -> case peanoSpec @m of
                    Reveal mv Refl -> case knownPeanoMinus @m @k of
                        Dict -> case knownPeanoPlus @k @(minusNat m k) of
                            Dict -> case peanoSpec @(plus k (minusNat m k)) of
                                Reveal kmv Refl -> case singNatSpec mv of
                                    Reveal sm Refl -> case singNatSpec kmv of
                                        Reveal skm Refl -> case galoisUnitLESpec kv mv of
                                            Reveal r Refl -> Reveal (MkNatLECat sm skm (PreStep r)) Refl
            )
            (\ @_ @_ _ -> MkEqMor MkThinEq)
        )
        ( MkGenNatTrans
            ( \ @n -> case peanoSpec @k of
                Reveal kv Refl -> case peanoSpec @n of
                    Reveal nv Refl -> case knownPeanoPlus @k @n of
                        Dict -> case knownPeanoMinus @(plus k n) @k of
                            Dict -> case peanoSpec @(minusNat (plus k n) k) of
                                Reveal knv Refl -> case singNatSpec knv of
                                    Reveal skn Refl -> case singNatSpec nv of
                                        Reveal sn Refl -> case galoisCounitLESpec kv nv of
                                            Reveal r Refl -> Reveal (MkNatLECat skn sn (PreStep r)) Refl
            )
            (\ @_ @_ _ -> MkEqMor MkThinEq)
        )
        (\ @_ -> MkEqMor MkThinEq)
        (\ @_ -> MkEqMor MkThinEq)

