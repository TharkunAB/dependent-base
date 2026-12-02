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

{- | Categorical monads ('CatMonad'), comonads ('CatComonad'), monoidal
categories ('MonoidalCategory'), monoid objects ('MonoidObject'), the monoidal
category of endofunctors ('EndoCat'), the two-way equivalence proving that a
monad is a monoid in the category of endofunctors
('monadToMonoidInEndofunctors', 'monoidInEndofunctorsToMonad',
'endoMonoidToMonad'), monads induced by adjunctions ('adjunctionToMonad'),
Kleisli categories and adjunctions ('Kleisli', 'kleisliAdjunction'),
Eilenberg-Moore algebra categories and adjunctions ('EMCat', 'emAdjunction'),
and concrete verified instances ('idMonad', 'maybeMonad', 'listMonad',
'readerMonad', 'pairComonad').
-}
module Data.Category.Monad.Dependent (
    -- * Categorical monads and comonads
    CatMonad (..),
    CatComonad (..),
    KnownCatMonad (..),

    -- * Monoidal categories and monoid objects
    MonUnit,
    TensorObj,
    TensorMor,
    LeftUnitor,
    LeftUnitorInv,
    RightUnitor,
    RightUnitorInv,
    Associator,
    AssociatorInv,
    MonoidalCategory (..),
    MonoidObject (..),

    -- * The monoidal category of endofunctors
    EndoCat (..),
    EndoHComp,
    endoHComp,
    EvalEndoComp,
    endoDomObj,
    endoCodObj,
    evalEndoSpec,
    endoMorNaturality,
    EndoCatEq (..),

    -- * A monad is a monoid in the category of endofunctors
    EndoMorNT,
    endoMorToNatTrans,
    EndoMonoid (..),
    monadToMonoidInEndofunctors,
    monoidInEndofunctorsToMonad,
    endoMonoidToMonad,
    monadRoundTrip,
    monoidRoundTrip,

    -- * Monads from adjunctions
    AdjMonadMuTag,
    adjunctionToMonad,

    -- * Kleisli category and adjunction
    Kleisli (..),
    UnKleisli,
    KleisliEq (..),
    KleisliFreeF,
    KleisliForgetF,
    KleisliUnitNT,
    KleisliCounitNT,
    kleisliAdjunction,

    -- * Eilenberg-Moore algebras and adjunction
    HEq (..),
    EMCarrier,
    EMStruct,
    EMExtra,
    IsEMAlgebra (..),
    FreeEMAlg,
    EMCat (..),
    EvalEM,
    emDomObj,
    evalEMSpec,
    emHomLaw,
    EMCatEq (..),
    EMFreeF,
    EMForgetF,
    EMUnitNT,
    EMCounitNT,
    emAdjunction,

    -- * Concrete verified monads, comonads, and endofunctor monoids
    IdMonadEtaNT,
    IdMonadMuNT,
    idMonad,
    idMonoidInEndo,
    MaybeEtaNT,
    MaybeMuNT,
    maybeMonad,
    maybeMonoidInEndo,
    ListEtaNT,
    ListMuNT,
    listMonad,
    listMonoidInEndo,
    ReaderEtaNT,
    ReaderMuNT,
    readerMonad,
    readerMonoidInEndo,
    PairEpsNT,
    PairDupNT,
    pairComonad,
) where

import Data.Category.Adjunction.Dependent (Adjunction (..))
import Data.Category.Dependent (CompMor, IdMor, MorEq)
import Data.Category.Functor.Dependent (
    CatObj,
    CompF,
    Dict (..),
    EqMor (..),
    EvalHask,
    FMap,
    FObj,
    FunctorExtra,
    GenCat (..),
    GenFunctor (..),
    GenNatTrans (..),
    HaskCat (..),
    HaskCatEq (..),
    HaskListF,
    HaskMaybeF,
    HaskPairF,
    IdF,
    IsGenCatIso (..),
    NtComp,
    PropagatesObj (..),
    compCongL,
    compCongR,
    evalHaskSpec,
    (~==),
 )
import Data.Category.Yoneda.Dependent (
    EqS (..),
    IsSetoid (..),
    SetoidExpF,
    SetoidFunEq (..),
    SetoidHom (..),
    SetoidHomEq (..),
 )
import Data.Kind (Constraint, Type)
import Data.List.Dependent ((++) (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), cong, sym, trans, (:~:) (Refl))
import Prelude (Maybe (..))

{- Note [A monad is a monoid in the category of endofunctors]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In a monoidal category @(M, I, Tensor, lambda, rho, alpha)@, a monoid object is
an object @m@ with morphisms @unit : I -> m@ and @mult : m Tensor m -> m@ that
satisfy:

  * Left unit:     @mult . (unit Tensor id_m) == lambda_m@
  * Right unit:    @mult . (id_m Tensor unit) == rho_m@
  * Associativity: @mult . (mult Tensor id_m) == mult . (id_m Tensor mult) . alpha_{m,m,m}@

In the endofunctor category @EndoCat hom = [C, C]@, the monoidal unit is @IdF@,
the tensor product on objects is functor composition @CompF g f hom@, the tensor
product on morphisms is horizontal composition @EndoHComp beta alpha@, and the
coherence isomorphisms ('EndoLeftUnitor', 'EndoRightUnitor', 'EndoAssoc') each
have identity components @IdMor hom ...@ at every object @a@.

Evaluating the three monoid laws pointwise at an object @a@ yields:

  * Left unit:     @mu_a . eta_{T a} == id_{T a}@
  * Right unit:    @mu_a . T(eta_a)  == id_{T a}@
  * Associativity: @mu_a . mu_{T a}  == mu_a . T(mu_a)@

which are precisely the three laws of 'CatMonad'. 'monadToMonoidInEndofunctors'
and 'monoidInEndofunctorsToMonad' prove both directions with machine-checked
round-trip identities ('monadRoundTrip', 'monoidRoundTrip').
-}

-- ---------------------------------------------------------------------------
-- Categorical monads and comonads
-- ---------------------------------------------------------------------------

-- | Endofunctor object action synonym fixing both kind arguments to the same object kind.
type EObj :: forall {obj}. Type -> obj -> obj
type EObj (t :: Type) (a :: obj) = FObj @obj @obj t a

-- | A categorical monad @(t, eta, mu)@ on a setoid-enriched category @hom@.
data CatMonad
    (hom :: obj -> obj -> Type)
    (t :: Type)
    (etaTag :: Type)
    (muTag :: Type)
    where
    MkCatMonad ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type}.
        (GenCat hom, GenFunctor t hom hom) =>
        -- | Unit natural transformation @eta : Id => T@.
        GenNatTrans etaTag hom hom IdF t ->
        -- | Multiplication natural transformation @mu : T . T => T@.
        GenNatTrans muTag hom hom (CompF t t hom) t ->
        -- | Left unit law: @mu_a . eta_{T a} == id_{T a}@.
        ( forall (a :: obj).
          (CatObj hom a) =>
          EqMor
            hom
            (EObj t a)
            (EObj t a)
            ( CompMor
                hom
                (EObj t a)
                (EObj t (EObj t a))
                (EObj t a)
                (NtComp muTag hom hom (CompF t t hom) t a)
                (NtComp etaTag hom hom IdF t (EObj t a))
            )
            (IdMor hom (EObj t a))
        ) ->
        -- | Right unit law: @mu_a . T(eta_a) == id_{T a}@.
        ( forall (a :: obj).
          (CatObj hom a) =>
          EqMor
            hom
            (EObj t a)
            (EObj t a)
            ( CompMor
                hom
                (EObj t a)
                (EObj t (EObj t a))
                (EObj t a)
                (NtComp muTag hom hom (CompF t t hom) t a)
                (FMap t hom hom a (EObj t a) (NtComp etaTag hom hom IdF t a))
            )
            (IdMor hom (EObj t a))
        ) ->
        -- | Associativity law: @mu_a . mu_{T a} == mu_a . T(mu_a)@.
        ( forall (a :: obj).
          (CatObj hom a) =>
          EqMor
            hom
            (EObj t (EObj t (EObj t a)))
            (EObj t a)
            ( CompMor
                hom
                (EObj t (EObj t (EObj t a)))
                (EObj t (EObj t a))
                (EObj t a)
                (NtComp muTag hom hom (CompF t t hom) t a)
                (NtComp muTag hom hom (CompF t t hom) t (EObj t a))
            )
            ( CompMor
                hom
                (EObj t (EObj t (EObj t a)))
                (EObj t (EObj t a))
                (EObj t a)
                (NtComp muTag hom hom (CompF t t hom) t a)
                (FMap t hom hom (EObj t (EObj t a)) (EObj t a) (NtComp muTag hom hom (CompF t t hom) t a))
            )
        ) ->
        CatMonad hom t etaTag muTag

-- | A categorical comonad @(w, eps, dup)@ on a setoid-enriched category @hom@.
data CatComonad
    (hom :: obj -> obj -> Type)
    (w :: Type)
    (epsTag :: Type)
    (dupTag :: Type)
    where
    MkCatComonad ::
        forall {obj} {hom :: obj -> obj -> Type} {w :: Type} {epsTag :: Type} {dupTag :: Type}.
        (GenCat hom, GenFunctor w hom hom) =>
        -- | Counit natural transformation @eps : W => Id@.
        GenNatTrans epsTag hom hom w IdF ->
        -- | Comultiplication natural transformation @dup : W => W . W@.
        GenNatTrans dupTag hom hom w (CompF w w hom) ->
        -- | Left counit law: @eps_{W a} . dup_a == id_{W a}@.
        ( forall (a :: obj).
          (CatObj hom a) =>
          EqMor
            hom
            (EObj w a)
            (EObj w a)
            ( CompMor
                hom
                (EObj w a)
                (EObj w (EObj w a))
                (EObj w a)
                (NtComp epsTag hom hom w IdF (EObj w a))
                (NtComp dupTag hom hom w (CompF w w hom) a)
            )
            (IdMor hom (EObj w a))
        ) ->
        -- | Right counit law: @W(eps_a) . dup_a == id_{W a}@.
        ( forall (a :: obj).
          (CatObj hom a) =>
          EqMor
            hom
            (EObj w a)
            (EObj w a)
            ( CompMor
                hom
                (EObj w a)
                (EObj w (EObj w a))
                (EObj w a)
                (FMap w hom hom (EObj w a) a (NtComp epsTag hom hom w IdF a))
                (NtComp dupTag hom hom w (CompF w w hom) a)
            )
            (IdMor hom (EObj w a))
        ) ->
        -- | Coassociativity law: @dup_{W a} . dup_a == W(dup_a) . dup_a@.
        ( forall (a :: obj).
          (CatObj hom a) =>
          EqMor
            hom
            (EObj w a)
            (EObj w (EObj w (EObj w a)))
            ( CompMor
                hom
                (EObj w a)
                (EObj w (EObj w a))
                (EObj w (EObj w (EObj w a)))
                (NtComp dupTag hom hom w (CompF w w hom) (EObj w a))
                (NtComp dupTag hom hom w (CompF w w hom) a)
            )
            ( CompMor
                hom
                (EObj w a)
                (EObj w (EObj w a))
                (EObj w (EObj w (EObj w a)))
                (FMap w hom hom (EObj w a) (EObj w (EObj w a)) (NtComp dupTag hom hom w (CompF w w hom) a))
                (NtComp dupTag hom hom w (CompF w w hom) a)
            )
        ) ->
        CatComonad hom w epsTag dupTag

-- | Typeclass associating a canonical 'CatMonad' dictionary with @(hom, t, etaTag, muTag)@.
class (GenCat hom, GenFunctor t hom hom) => KnownCatMonad (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) where
    -- | The canonical 'CatMonad' structure.
    catMonad :: CatMonad hom t etaTag muTag

-- ---------------------------------------------------------------------------
-- Equational helpers for categorical proofs
-- ---------------------------------------------------------------------------

compCongLId ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    foreach (g :: hom b b) ->
    foreach (f :: hom a b) ->
    EqMor hom b b g (IdMor hom b) ->
    EqMor hom a b (CompMor hom a b b g f) f
compCongLId g f eqG =
    case idSpec @_ @hom @b of
        Reveal idB Refl -> compCongL g idB f eqG ~== idLeftE f

compCongRId ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    foreach (g :: hom a b) ->
    foreach (f :: hom a a) ->
    EqMor hom a a f (IdMor hom a) ->
    EqMor hom a b (CompMor hom a a b g f) g
compCongRId g f eqF =
    case idSpec @_ @hom @a of
        Reveal idA Refl -> compCongR g f idA eqF ~== idRightE g

compCongRIdRight ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    EqMor hom a c (CompMor hom a b c g (CompMor hom a a b f (IdMor hom a))) (CompMor hom a b c g f)
compCongRIdRight g f =
    case idSpec @_ @hom @a of
        Reveal idA Refl -> case compSpec @_ @hom f idA of
            Reveal fId Refl -> compCongR g fId f (idRightE f)

compCongRIdLeft ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    EqMor hom a c (CompMor hom a b c g (CompMor hom a b b (IdMor hom b) f)) (CompMor hom a b c g f)
compCongRIdLeft g f =
    case idSpec @_ @hom @b of
        Reveal idB Refl -> case compSpec @_ @hom idB f of
            Reveal idF Refl -> compCongR g idF f (idLeftE f)

pasteNatSquare ::
    forall {obj} {hom :: obj -> obj -> Type} {x1 :: obj} {x2 :: obj} {y1 :: obj} {y2 :: obj} {z1 :: obj} {z2 :: obj}.
    (GenCat hom, CatObj hom x1, CatObj hom x2, CatObj hom y1, CatObj hom y2, CatObj hom z1, CatObj hom z2) =>
    foreach (bb :: hom y2 z2) ->
    foreach (ba :: hom y1 z1) ->
    foreach (ab :: hom x2 y2) ->
    foreach (aa :: hom x1 y1) ->
    foreach (fk :: hom x1 x2) ->
    foreach (mk :: hom y1 y2) ->
    foreach (gk :: hom z1 z2) ->
    EqMor hom x1 y2 (CompMor hom x1 x2 y2 ab fk) (CompMor hom x1 y1 y2 mk aa) ->
    EqMor hom y1 z2 (CompMor hom y1 y2 z2 bb mk) (CompMor hom y1 z1 z2 gk ba) ->
    EqMor hom x1 z2 (CompMor hom x1 x2 z2 (CompMor hom x2 y2 z2 bb ab) fk) (CompMor hom x1 z1 z2 gk (CompMor hom x1 y1 z1 ba aa))
pasteNatSquare bb ba ab aa fk mk gk sqA sqB =
    case compSpec @_ @hom ab fk of
        Reveal abFk Refl -> case compSpec @_ @hom mk aa of
            Reveal mkAa Refl -> case compSpec @_ @hom bb mk of
                Reveal bbMk Refl -> case compSpec @_ @hom gk ba of
                    Reveal gkBa Refl ->
                        compAssocE bb ab fk
                            ~== compCongR bb abFk mkAa sqA
                            ~== eqSym (compAssocE bb mk aa)
                            ~== compCongL bbMk gkBa aa sqB
                            ~== compAssocE gk ba aa

compCongRFMapComp ::
    forall {obj} {hom :: obj -> obj -> Type} (t :: Type) {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
    (GenCat hom, GenFunctor t hom hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d) =>
    foreach (g :: hom (EObj t c) d) ->
    foreach (f2 :: hom b c) ->
    foreach (f1 :: hom a b) ->
    EqMor
        hom
        (EObj t a)
        d
        (CompMor hom (EObj t a) (EObj t c) d g (FMap t hom hom a c (CompMor hom a b c f2 f1)))
        (CompMor hom (EObj t a) (EObj t c) d g (CompMor hom (EObj t a) (EObj t b) (EObj t c) (FMap t hom hom b c f2) (FMap t hom hom a b f1)))
compCongRFMapComp g f2 f1 =
    case fObjDict @_ @_ @t @hom @hom @a of
        Dict -> case fObjDict @_ @_ @t @hom @hom @b of
            Dict -> case fObjDict @_ @_ @t @hom @hom @c of
                Dict -> case compSpec @_ @hom f2 f1 of
                    Reveal f21 Refl -> case fMapSpec @_ @_ @t @hom @hom f21 of
                        Reveal tf21 Refl -> case fMapSpec @_ @_ @t @hom @hom f2 of
                            Reveal tf2 Refl -> case fMapSpec @_ @_ @t @hom @hom f1 of
                                Reveal tf1 Refl -> case compSpec @_ @hom tf2 tf1 of
                                    Reveal tf2tf1 Refl -> compCongR g tf21 tf2tf1 (fMapComp @_ @_ @t @hom @hom f2 f1)

compCongRAssocSym ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj} {e :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d, CatObj hom e) =>
    foreach (k :: hom d e) ->
    foreach (h :: hom c d) ->
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    EqMor
        hom
        a
        e
        (CompMor hom a d e k (CompMor hom a c d h (CompMor hom a b c g f)))
        (CompMor hom a d e k (CompMor hom a b d (CompMor hom b c d h g) f))
compCongRAssocSym k h g f =
    case compSpec @_ @hom g f of
        Reveal gf Refl -> case compSpec @_ @hom h gf of
            Reveal lhs Refl -> case compSpec @_ @hom h g of
                Reveal hg Refl -> case compSpec @_ @hom hg f of
                    Reveal rhs Refl -> compCongR k lhs rhs (eqSym (compAssocE h g f))

-- ---------------------------------------------------------------------------
-- Monoidal categories and monoid objects
-- ---------------------------------------------------------------------------

-- | Monoidal unit object @I@ of a monoidal category @hom@.
type family MonUnit (hom :: obj -> obj -> Type) :: obj

-- | Tensor product of two objects @a Tensor b@ in a monoidal category @hom@.
type family TensorObj (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) :: obj

-- | Tensor product of two morphisms @f Tensor g@ in a monoidal category @hom@.
type family TensorMor
    (hom :: obj -> obj -> Type)
    (a1 :: obj)
    (b1 :: obj)
    (a2 :: obj)
    (b2 :: obj)
    (f :: hom a1 b1)
    (g :: hom a2 b2) ::
    hom (TensorObj hom a1 a2) (TensorObj hom b1 b2)

-- | Left unitor morphism @lambda_a : I Tensor a -> a@.
type family LeftUnitor (hom :: obj -> obj -> Type) (a :: obj) :: hom (TensorObj hom (MonUnit hom) a) a

-- | Inverse left unitor morphism @lambda_a^{-1} : a -> I Tensor a@.
type family LeftUnitorInv (hom :: obj -> obj -> Type) (a :: obj) :: hom a (TensorObj hom (MonUnit hom) a)

-- | Right unitor morphism @rho_a : a Tensor I -> a@.
type family RightUnitor (hom :: obj -> obj -> Type) (a :: obj) :: hom (TensorObj hom a (MonUnit hom)) a

-- | Inverse right unitor morphism @rho_a^{-1} : a -> a Tensor I@.
type family RightUnitorInv (hom :: obj -> obj -> Type) (a :: obj) :: hom a (TensorObj hom a (MonUnit hom))

-- | Associator morphism @alpha_{a,b,c} : (a Tensor b) Tensor c -> a Tensor (b Tensor c)@.
type family Associator
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (c :: obj) ::
    hom (TensorObj hom (TensorObj hom a b) c) (TensorObj hom a (TensorObj hom b c))

-- | Inverse associator morphism @alpha_{a,b,c}^{-1} : a Tensor (b Tensor c) -> (a Tensor b) Tensor c@.
type family AssociatorInv
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (c :: obj) ::
    hom (TensorObj hom a (TensorObj hom b c)) (TensorObj hom (TensorObj hom a b) c)

-- | A monoidal category @(hom, I, Tensor, lambda, rho, alpha)@ satisfying
-- bifunctoriality, unitor/associator invertibility, and the triangle and
-- pentagon coherence laws.
class (GenCat hom) => MonoidalCategory (hom :: obj -> obj -> Type) where
    -- | Object well-formedness of the monoidal unit @I@.
    monUnitObj :: Dict (CatObj hom (MonUnit hom))

    -- | Object well-formedness of the tensor product @a Tensor b@.
    tensorObjDict ::
        forall (a :: obj) (b :: obj).
        (CatObj hom a, CatObj hom b) =>
        Dict (CatObj hom (TensorObj hom a b))

    -- | Runtime tensor product of morphisms paired with its 'Inspect' witness.
    tensorMorSpec ::
        forall {a1 :: obj} {b1 :: obj} {a2 :: obj} {b2 :: obj}.
        (CatObj hom a1, CatObj hom b1, CatObj hom a2, CatObj hom b2) =>
        foreach (f :: hom a1 b1) ->
        foreach (g :: hom a2 b2) ->
        Inspect (TensorMor hom a1 b1 a2 b2 f g)

    -- | Tensor product respects morphism equivalence in both arguments.
    tensorCong ::
        forall {a1 :: obj} {b1 :: obj} {a2 :: obj} {b2 :: obj}.
        (CatObj hom a1, CatObj hom b1, CatObj hom a2, CatObj hom b2) =>
        foreach (f1 :: hom a1 b1) ->
        foreach (f2 :: hom a1 b1) ->
        foreach (g1 :: hom a2 b2) ->
        foreach (g2 :: hom a2 b2) ->
        EqMor hom a1 b1 f1 f2 ->
        EqMor hom a2 b2 g1 g2 ->
        EqMor
            hom
            (TensorObj hom a1 a2)
            (TensorObj hom b1 b2)
            (TensorMor hom a1 b1 a2 b2 f1 g1)
            (TensorMor hom a1 b1 a2 b2 f2 g2)

    -- | Tensor preserves identities: @id_a Tensor id_b == id_{a Tensor b}@.
    tensorId ::
        forall (a :: obj) (b :: obj).
        (CatObj hom a, CatObj hom b) =>
        EqMor
            hom
            (TensorObj hom a b)
            (TensorObj hom a b)
            (TensorMor hom a a b b (IdMor hom a) (IdMor hom b))
            (IdMor hom (TensorObj hom a b))

    -- | Tensor preserves composition (interchange):
    -- @(f2 . f1) Tensor (g2 . g1) == (f2 Tensor g2) . (f1 Tensor g1)@.
    tensorComp ::
        forall {a1 :: obj} {b1 :: obj} {c1 :: obj} {a2 :: obj} {b2 :: obj} {c2 :: obj}.
        (CatObj hom a1, CatObj hom b1, CatObj hom c1, CatObj hom a2, CatObj hom b2, CatObj hom c2) =>
        foreach (f2 :: hom b1 c1) ->
        foreach (f1 :: hom a1 b1) ->
        foreach (g2 :: hom b2 c2) ->
        foreach (g1 :: hom a2 b2) ->
        EqMor
            hom
            (TensorObj hom a1 a2)
            (TensorObj hom c1 c2)
            ( TensorMor
                hom
                a1
                c1
                a2
                c2
                (CompMor hom a1 b1 c1 f2 f1)
                (CompMor hom a2 b2 c2 g2 g1)
            )
            ( CompMor
                hom
                (TensorObj hom a1 a2)
                (TensorObj hom b1 b2)
                (TensorObj hom c1 c2)
                (TensorMor hom b1 c1 b2 c2 f2 g2)
                (TensorMor hom a1 b1 a2 b2 f1 g1)
            )

    -- | Runtime witness for @LeftUnitor hom a@.
    leftUnitorSpec :: forall (a :: obj). (CatObj hom a) => Inspect (LeftUnitor hom a)

    -- | Runtime witness for @LeftUnitorInv hom a@.
    leftUnitorInvSpec :: forall (a :: obj). (CatObj hom a) => Inspect (LeftUnitorInv hom a)

    -- | Proof that @LeftUnitor@ and @LeftUnitorInv@ are mutual inverses.
    leftUnitorIso ::
        forall (a :: obj).
        (CatObj hom a) =>
        IsGenCatIso hom (TensorObj hom (MonUnit hom) a) a (LeftUnitor hom a) (LeftUnitorInv hom a)

    -- | Runtime witness for @RightUnitor hom a@.
    rightUnitorSpec :: forall (a :: obj). (CatObj hom a) => Inspect (RightUnitor hom a)

    -- | Runtime witness for @RightUnitorInv hom a@.
    rightUnitorInvSpec :: forall (a :: obj). (CatObj hom a) => Inspect (RightUnitorInv hom a)

    -- | Proof that @RightUnitor@ and @RightUnitorInv@ are mutual inverses.
    rightUnitorIso ::
        forall (a :: obj).
        (CatObj hom a) =>
        IsGenCatIso hom (TensorObj hom a (MonUnit hom)) a (RightUnitor hom a) (RightUnitorInv hom a)

    -- | Runtime witness for @Associator hom a b c@.
    associatorSpec ::
        forall (a :: obj) (b :: obj) (c :: obj).
        (CatObj hom a, CatObj hom b, CatObj hom c) =>
        Inspect (Associator hom a b c)

    -- | Runtime witness for @AssociatorInv hom a b c@.
    associatorInvSpec ::
        forall (a :: obj) (b :: obj) (c :: obj).
        (CatObj hom a, CatObj hom b, CatObj hom c) =>
        Inspect (AssociatorInv hom a b c)

    -- | Proof that @Associator@ and @AssociatorInv@ are mutual inverses.
    associatorIso ::
        forall (a :: obj) (b :: obj) (c :: obj).
        (CatObj hom a, CatObj hom b, CatObj hom c) =>
        IsGenCatIso
            hom
            (TensorObj hom (TensorObj hom a b) c)
            (TensorObj hom a (TensorObj hom b c))
            (Associator hom a b c)
            (AssociatorInv hom a b c)

    -- | Triangle coherence law: @(id_a Tensor lambda_b) . alpha_{a, I, b} == rho_a Tensor id_b@.
    monoidalTriangle ::
        forall (a :: obj) (b :: obj).
        (CatObj hom a, CatObj hom b) =>
        EqMor
            hom
            (TensorObj hom (TensorObj hom a (MonUnit hom)) b)
            (TensorObj hom a b)
            ( CompMor
                hom
                (TensorObj hom (TensorObj hom a (MonUnit hom)) b)
                (TensorObj hom a (TensorObj hom (MonUnit hom) b))
                (TensorObj hom a b)
                (TensorMor hom a a (TensorObj hom (MonUnit hom) b) b (IdMor hom a) (LeftUnitor hom b))
                (Associator hom a (MonUnit hom) b)
            )
            (TensorMor hom (TensorObj hom a (MonUnit hom)) a b b (RightUnitor hom a) (IdMor hom b))

    -- | Pentagon coherence law for four objects @(a, b, c, d)@.
    monoidalPentagon ::
        forall (a :: obj) (b :: obj) (c :: obj) (d :: obj).
        (CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d) =>
        EqMor
            hom
            (TensorObj hom (TensorObj hom (TensorObj hom a b) c) d)
            (TensorObj hom a (TensorObj hom b (TensorObj hom c d)))
            ( CompMor
                hom
                (TensorObj hom (TensorObj hom (TensorObj hom a b) c) d)
                (TensorObj hom (TensorObj hom a b) (TensorObj hom c d))
                (TensorObj hom a (TensorObj hom b (TensorObj hom c d)))
                (Associator hom a b (TensorObj hom c d))
                (Associator hom (TensorObj hom a b) c d)
            )
            ( CompMor
                hom
                (TensorObj hom (TensorObj hom (TensorObj hom a b) c) d)
                (TensorObj hom a (TensorObj hom (TensorObj hom b c) d))
                (TensorObj hom a (TensorObj hom b (TensorObj hom c d)))
                (TensorMor hom a a (TensorObj hom (TensorObj hom b c) d) (TensorObj hom b (TensorObj hom c d)) (IdMor hom a) (Associator hom b c d))
                ( CompMor
                    hom
                    (TensorObj hom (TensorObj hom (TensorObj hom a b) c) d)
                    (TensorObj hom (TensorObj hom a (TensorObj hom b c)) d)
                    (TensorObj hom a (TensorObj hom (TensorObj hom b c) d))
                    (Associator hom a (TensorObj hom b c) d)
                    (TensorMor hom (TensorObj hom (TensorObj hom a b) c) (TensorObj hom a (TensorObj hom b c)) d d (Associator hom a b c) (IdMor hom d))
                )
            )

-- | A monoid object @(m, unit, mult)@ inside a monoidal category @hom@.
data MonoidObject
    (hom :: obj -> obj -> Type)
    (m :: obj)
    (unit :: hom (MonUnit hom) m)
    (mult :: hom (TensorObj hom m m) m)
    where
    MkMonoidObject ::
        forall {obj} {hom :: obj -> obj -> Type} {m :: obj}
               {unit :: hom (MonUnit hom) m}
               {mult :: hom (TensorObj hom m m) m}.
        (MonoidalCategory hom, CatObj hom m) =>
        -- | Runtime witness for the unit morphism @unit : I -> m@.
        Inspect unit ->
        -- | Runtime witness for the multiplication morphism @mult : m Tensor m -> m@.
        Inspect mult ->
        -- | Left unit law: @mult . (unit Tensor id_m) == lambda_m@.
        EqMor
            hom
            (TensorObj hom (MonUnit hom) m)
            m
            ( CompMor
                hom
                (TensorObj hom (MonUnit hom) m)
                (TensorObj hom m m)
                m
                mult
                (TensorMor hom (MonUnit hom) m m m unit (IdMor hom m))
            )
            (LeftUnitor hom m) ->
        -- | Right unit law: @mult . (id_m Tensor unit) == rho_m@.
        EqMor
            hom
            (TensorObj hom m (MonUnit hom))
            m
            ( CompMor
                hom
                (TensorObj hom m (MonUnit hom))
                (TensorObj hom m m)
                m
                mult
                (TensorMor hom m m (MonUnit hom) m (IdMor hom m) unit)
            )
            (RightUnitor hom m) ->
        -- | Associativity law: @mult . (mult Tensor id_m) == mult . (id_m Tensor mult) . alpha_{m,m,m}@.
        EqMor
            hom
            (TensorObj hom (TensorObj hom m m) m)
            m
            ( CompMor
                hom
                (TensorObj hom (TensorObj hom m m) m)
                (TensorObj hom m m)
                m
                mult
                (TensorMor hom (TensorObj hom m m) m m m mult (IdMor hom m))
            )
            ( CompMor
                hom
                (TensorObj hom (TensorObj hom m m) m)
                (TensorObj hom m (TensorObj hom m m))
                m
                ( CompMor
                    hom
                    (TensorObj hom m (TensorObj hom m m))
                    (TensorObj hom m m)
                    m
                    mult
                    (TensorMor hom m m (TensorObj hom m m) m (IdMor hom m) mult)
                )
                (Associator hom m m m)
            ) ->
        MonoidObject hom m unit mult

-- ---------------------------------------------------------------------------
-- The monoidal category of endofunctors EndoCat hom = [C, C]
-- ---------------------------------------------------------------------------

-- | Morphisms in the category of endofunctors @[C, C]@ on @hom@.
--
-- Objects are endofunctors @f@ satisfying @GenFunctor f hom hom@. Morphisms are
-- natural transformations built from identity, vertical composition, named
-- natural transformations, left and right whiskering, and the canonical coherence
-- isomorphisms for functor composition.
data EndoCat (hom :: obj -> obj -> Type) (f :: Type) (g :: Type) where
    EndoId :: forall {obj} {hom :: obj -> obj -> Type} (f :: Type). EndoCat hom f f
    EndoComp ::
        forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type} {h :: Type}.
        EndoCat hom g h ->
        EndoCat hom f g ->
        EndoCat hom f h
    EndoBase ::
        forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type} (tag :: Type).
        GenNatTrans tag hom hom f g ->
        EndoCat hom f g
    EndoWhiskerL ::
        forall {obj} {hom :: obj -> obj -> Type} (k :: Type) {f :: Type} {g :: Type}.
        EndoCat hom f g ->
        EndoCat hom (CompF k f hom) (CompF k g hom)
    EndoWhiskerR ::
        forall {obj} {hom :: obj -> obj -> Type} (k :: Type) {f :: Type} {g :: Type}.
        EndoCat hom f g ->
        EndoCat hom (CompF f k hom) (CompF g k hom)
    EndoLeftUnitor :: forall {obj} {hom :: obj -> obj -> Type} (f :: Type). EndoCat hom (CompF IdF f hom) f
    EndoLeftUnitorInv :: forall {obj} {hom :: obj -> obj -> Type} (f :: Type). EndoCat hom f (CompF IdF f hom)
    EndoRightUnitor :: forall {obj} {hom :: obj -> obj -> Type} (f :: Type). EndoCat hom (CompF f IdF hom) f
    EndoRightUnitorInv :: forall {obj} {hom :: obj -> obj -> Type} (f :: Type). EndoCat hom f (CompF f IdF hom)
    EndoAssoc ::
        forall {obj} {hom :: obj -> obj -> Type} (h :: Type) (g :: Type) (f :: Type).
        EndoCat hom (CompF (CompF h g hom) f hom) (CompF h (CompF g f hom) hom)
    EndoAssocInv ::
        forall {obj} {hom :: obj -> obj -> Type} (h :: Type) (g :: Type) (f :: Type).
        EndoCat hom (CompF h (CompF g f hom) hom) (CompF (CompF h g hom) f hom)

-- | Horizontal composition of endofunctor morphisms: @beta * alpha = (beta |> g) . (h <| alpha)@.
type EndoHComp ::
    forall {obj} {hom :: obj -> obj -> Type} {h :: Type} {k :: Type} {f :: Type} {g :: Type}.
    EndoCat hom h k ->
    EndoCat hom f g ->
    EndoCat hom (CompF h f hom) (CompF k g hom)
type EndoHComp (beta :: EndoCat hom h k) (alpha :: EndoCat hom f g) =
    EndoComp (EndoWhiskerR @g beta) (EndoWhiskerL @h alpha)

endoWhiskerLSpec ::
    forall {obj} {hom :: obj -> obj -> Type} (k :: Type) {f :: Type} {g :: Type}.
    foreach (alpha :: EndoCat hom f g) ->
    Inspect (EndoWhiskerL @k alpha)
endoWhiskerLSpec alpha = Reveal (EndoWhiskerL alpha) Refl

endoWhiskerRSpec ::
    forall {obj} {hom :: obj -> obj -> Type} (k :: Type) {f :: Type} {g :: Type}.
    foreach (beta :: EndoCat hom f g) ->
    Inspect (EndoWhiskerR @k beta)
endoWhiskerRSpec beta = Reveal (EndoWhiskerR beta) Refl

revealEndoComp ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type} {h :: Type}.
    foreach (b :: EndoCat hom g h) ->
    foreach (a :: EndoCat hom f g) ->
    Inspect (EndoComp b a)
revealEndoComp b a = Reveal (EndoComp b a) Refl

-- | Runtime horizontal composition of endofunctor morphisms paired with 'Inspect'.
endoHComp ::
    forall {obj} {hom :: obj -> obj -> Type} {h :: Type} {k :: Type} {f :: Type} {g :: Type}.
    foreach (beta :: EndoCat hom h k) ->
    foreach (alpha :: EndoCat hom f g) ->
    Inspect (EndoHComp beta alpha)
endoHComp beta alpha = case endoWhiskerRSpec @g beta of
    Reveal wR Refl -> case endoWhiskerLSpec @h alpha of
        Reveal wL Refl -> revealEndoComp wR wL

-- | Evaluate an 'EndoCat' morphism at an object @a :: obj@.
type EvalEndoComp ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type}.
    EndoCat hom f g -> forall (a :: obj) -> hom (EObj f a) (EObj g a)
type family EvalEndoComp m a where
    EvalEndoComp (EndoId @f :: EndoCat hom f f) a = IdMor hom (EObj f a)
    EvalEndoComp (EndoComp (beta :: EndoCat hom g h) (alpha :: EndoCat hom f g)) a =
        CompMor hom (EObj f a) (EObj g a) (EObj h a) (EvalEndoComp beta a) (EvalEndoComp alpha a)
    EvalEndoComp (EndoBase @tag _ :: EndoCat hom f g) a =
        NtComp tag hom hom f g a
    EvalEndoComp (EndoWhiskerL @k (alpha :: EndoCat hom f1 g1) :: EndoCat hom (CompF k f1 hom) (CompF k g1 hom)) a =
        FMap k hom hom (EObj f1 a) (EObj g1 a) (EvalEndoComp alpha a)
    EvalEndoComp (EndoWhiskerR @k (beta :: EndoCat hom f1 g1) :: EndoCat hom (CompF f1 k hom) (CompF g1 k hom)) a =
        EvalEndoComp beta (EObj k a)
    EvalEndoComp (EndoLeftUnitor @f :: EndoCat hom (CompF IdF f hom) f) a = IdMor hom (EObj f a)
    EvalEndoComp (EndoLeftUnitorInv @f :: EndoCat hom f (CompF IdF f hom)) a = IdMor hom (EObj f a)
    EvalEndoComp (EndoRightUnitor @f :: EndoCat hom (CompF f IdF hom) f) a = IdMor hom (EObj f a)
    EvalEndoComp (EndoRightUnitorInv @f :: EndoCat hom f (CompF f IdF hom)) a = IdMor hom (EObj f a)
    EvalEndoComp (EndoAssoc @h @g @f :: EndoCat hom (CompF (CompF h g hom) f hom) (CompF h (CompF g f hom) hom)) a =
        IdMor hom (EObj h (EObj g (EObj f a)))
    EvalEndoComp (EndoAssocInv @h @g @f :: EndoCat hom (CompF h (CompF g f hom) hom) (CompF (CompF h g hom) f hom)) a =
        IdMor hom (EObj h (EObj g (EObj f a)))

-- | Propagate endofunctor well-formedness forward along an 'EndoCat' morphism.
endoCodObj ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type}.
    (GenCat hom) =>
    Dict (GenFunctor f hom hom) ->
    EndoCat hom f g ->
    Dict (GenFunctor g hom hom)
endoCodObj d EndoId = d
endoCodObj d (EndoComp beta alpha) = endoCodObj (endoCodObj d alpha) beta
endoCodObj _ (EndoBase (MkGenNatTrans _ _)) = Dict
endoCodObj d (EndoWhiskerL alpha) = case d of
    Dict -> case fExtraDict @_ @_ @f @hom @hom of
        Dict -> case endoCodObj Dict alpha of
            Dict -> Dict
endoCodObj d (EndoWhiskerR beta) = case d of
    Dict -> case fExtraDict @_ @_ @f @hom @hom of
        Dict -> case endoCodObj Dict beta of
            Dict -> Dict
endoCodObj d EndoLeftUnitor = case d of
    Dict -> case fExtraDict @_ @_ @f @hom @hom of
        Dict -> Dict
endoCodObj d EndoLeftUnitorInv = case d of
    Dict -> Dict
endoCodObj d EndoRightUnitor = case d of
    Dict -> case fExtraDict @_ @_ @f @hom @hom of
        Dict -> Dict
endoCodObj d EndoRightUnitorInv = case d of
    Dict -> Dict
endoCodObj d (EndoAssoc @h1 @g1 @_) = case d of
    Dict -> case fExtraDict @_ @_ @f @hom @hom of
        Dict -> case fExtraDict @_ @_ @(CompF h1 g1 hom) @hom @hom of
            Dict -> Dict
endoCodObj d (EndoAssocInv @_ @g1 @f1) = case d of
    Dict -> case fExtraDict @_ @_ @f @hom @hom of
        Dict -> case fExtraDict @_ @_ @(CompF g1 f1 hom) @hom @hom of
            Dict -> Dict

-- | Propagate endofunctor well-formedness backward along an 'EndoCat' morphism.
endoDomObj ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type}.
    (GenCat hom) =>
    Dict (GenFunctor g hom hom) ->
    EndoCat hom f g ->
    Dict (GenFunctor f hom hom)
endoDomObj d EndoId = d
endoDomObj d (EndoComp beta alpha) = endoDomObj (endoDomObj d beta) alpha
endoDomObj _ (EndoBase (MkGenNatTrans _ _)) = Dict
endoDomObj d (EndoWhiskerL alpha) = case d of
    Dict -> case fExtraDict @_ @_ @g @hom @hom of
        Dict -> case endoDomObj Dict alpha of
            Dict -> Dict
endoDomObj d (EndoWhiskerR beta) = case d of
    Dict -> case fExtraDict @_ @_ @g @hom @hom of
        Dict -> case endoDomObj Dict beta of
            Dict -> Dict
endoDomObj d EndoLeftUnitor = case d of
    Dict -> Dict
endoDomObj d EndoLeftUnitorInv = case d of
    Dict -> case fExtraDict @_ @_ @g @hom @hom of
        Dict -> Dict
endoDomObj d EndoRightUnitor = case d of
    Dict -> Dict
endoDomObj d EndoRightUnitorInv = case d of
    Dict -> case fExtraDict @_ @_ @g @hom @hom of
        Dict -> Dict
endoDomObj d (EndoAssoc @_ @g1 @f1) = case d of
    Dict -> case fExtraDict @_ @_ @g @hom @hom of
        Dict -> case fExtraDict @_ @_ @(CompF g1 f1 hom) @hom @hom of
            Dict -> Dict
endoDomObj d (EndoAssocInv @h1 @g1 @_) = case d of
    Dict -> case fExtraDict @_ @_ @g @hom @hom of
        Dict -> case fExtraDict @_ @_ @(CompF h1 g1 hom) @hom @hom of
            Dict -> Dict

evalEndoSpecComp ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {mid :: Type} {g :: Type} (a :: obj).
    (GenCat hom, CatObj hom a) =>
    Dict (GenFunctor f hom hom) ->
    foreach (beta :: EndoCat hom mid g) ->
    foreach (alpha :: EndoCat hom f mid) ->
    Inspect (CompMor hom (EObj f a) (EObj mid a) (EObj g a) (EvalEndoComp beta a) (EvalEndoComp alpha a))
evalEndoSpecComp dF@Dict beta alpha =
    case endoCodObj dF alpha of
        dMid@Dict -> case endoCodObj dMid beta of
            Dict -> case fObjDict @_ @_ @f @hom @hom @a of
                Dict -> case fObjDict @_ @_ @mid @hom @hom @a of
                    Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                        Dict -> case evalEndoSpecWith @a dMid beta of
                            Reveal rb Refl -> case evalEndoSpecWith @a dF alpha of
                                Reveal ra Refl -> compSpec @_ @hom rb ra

evalEndoSpecWhiskerL ::
    forall {obj} {hom :: obj -> obj -> Type} {k :: Type} {f1 :: Type} {g1 :: Type} (a :: obj).
    (GenCat hom, CatObj hom a) =>
    Dict (GenFunctor (CompF k f1 hom) hom hom) ->
    foreach (alpha :: EndoCat hom f1 g1) ->
    Inspect (FMap k hom hom (EObj f1 a) (EObj g1 a) (EvalEndoComp alpha a))
evalEndoSpecWhiskerL Dict alpha =
    case fExtraDict @_ @_ @(CompF k f1 hom) @hom @hom of
        Dict -> case endoCodObj Dict alpha of
            Dict -> case fObjDict @_ @_ @f1 @hom @hom @a of
                Dict -> case fObjDict @_ @_ @g1 @hom @hom @a of
                    Dict -> case evalEndoSpecWith @a Dict alpha of
                        Reveal ra Refl -> fMapSpec @_ @_ @k @hom @hom ra

evalEndoSpecWhiskerR ::
    forall {obj} {hom :: obj -> obj -> Type} {k :: Type} {f1 :: Type} {g1 :: Type} (a :: obj).
    (GenCat hom, CatObj hom a) =>
    Dict (GenFunctor (CompF f1 k hom) hom hom) ->
    foreach (beta :: EndoCat hom f1 g1) ->
    Inspect (EvalEndoComp beta (EObj k a))
evalEndoSpecWhiskerR Dict beta =
    case fExtraDict @_ @_ @(CompF f1 k hom) @hom @hom of
        Dict -> case fObjDict @_ @_ @k @hom @hom @a of
            Dict -> evalEndoSpecWith @(EObj k a) Dict beta

evalEndoSpecWith ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type} (a :: obj).
    (GenCat hom, CatObj hom a) =>
    Dict (GenFunctor f hom hom) ->
    foreach (m :: EndoCat hom f g) ->
    Inspect (EvalEndoComp m a)
evalEndoSpecWith Dict EndoId =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> idSpec @_ @hom @(EObj f a)
evalEndoSpecWith dF (EndoComp beta alpha) = evalEndoSpecComp @a dF beta alpha
evalEndoSpecWith _ (EndoBase (MkGenNatTrans c _)) = c @a
evalEndoSpecWith dF (EndoWhiskerL alpha) = evalEndoSpecWhiskerL @a dF alpha
evalEndoSpecWith dF (EndoWhiskerR beta) = evalEndoSpecWhiskerR @a dF beta
evalEndoSpecWith Dict EndoLeftUnitor =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> idSpec @_ @hom @(EObj f a)
evalEndoSpecWith Dict EndoLeftUnitorInv =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> idSpec @_ @hom @(EObj f a)
evalEndoSpecWith Dict EndoRightUnitor =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> idSpec @_ @hom @(EObj f a)
evalEndoSpecWith Dict EndoRightUnitorInv =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> idSpec @_ @hom @(EObj f a)
evalEndoSpecWith Dict EndoAssoc =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> idSpec @_ @hom @(EObj f a)
evalEndoSpecWith Dict EndoAssocInv =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> idSpec @_ @hom @(EObj f a)

-- | Runtime evaluation of an 'EndoCat' morphism at an object @a@, paired with 'Inspect'.
evalEndoSpec ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type} (a :: obj).
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom, CatObj hom a) =>
    foreach (m :: EndoCat hom f g) ->
    Inspect (EvalEndoComp m a)
evalEndoSpec m = evalEndoSpecWith @a Dict m

-- | Naturality for identity-component coherence morphisms.
endoIdCompNat ::
    forall {obj} {hom :: obj -> obj -> Type} (f :: Type) {a :: obj} {b :: obj}.
    (GenCat hom, GenFunctor f hom hom, CatObj hom a, CatObj hom b) =>
    foreach (k :: hom a b) ->
    EqMor
        hom
        (EObj f a)
        (EObj f b)
        (CompMor hom (EObj f a) (EObj f b) (EObj f b) (IdMor hom (EObj f b)) (FMap f hom hom a b k))
        (CompMor hom (EObj f a) (EObj f a) (EObj f b) (FMap f hom hom a b k) (IdMor hom (EObj f a)))
endoIdCompNat k =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> case fObjDict @_ @_ @f @hom @hom @b of
            Dict -> case fMapSpec @_ @_ @f @hom @hom k of
                Reveal fk Refl -> idLeftE fk ~== eqSym (idRightE fk)

endoNatComp ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {mid :: Type} {g :: Type} {a :: obj} {b :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    Dict (GenFunctor f hom hom) ->
    Dict (GenFunctor g hom hom) ->
    foreach (beta :: EndoCat hom mid g) ->
    foreach (alpha :: EndoCat hom f mid) ->
    foreach (k :: hom a b) ->
    EqMor
        hom
        (EObj f a)
        (EObj g b)
        (CompMor hom (EObj f a) (EObj f b) (EObj g b) (CompMor hom (EObj f b) (EObj mid b) (EObj g b) (EvalEndoComp beta b) (EvalEndoComp alpha b)) (FMap f hom hom a b k))
        (CompMor hom (EObj f a) (EObj g a) (EObj g b) (FMap g hom hom a b k) (CompMor hom (EObj f a) (EObj mid a) (EObj g a) (EvalEndoComp beta a) (EvalEndoComp alpha a)))
endoNatComp dF@Dict dG@Dict beta alpha k =
    case endoCodObj dF alpha of
        dMid@Dict -> case fObjDict @_ @_ @f @hom @hom @a of
            Dict -> case fObjDict @_ @_ @f @hom @hom @b of
                Dict -> case fObjDict @_ @_ @mid @hom @hom @a of
                    Dict -> case fObjDict @_ @_ @mid @hom @hom @b of
                        Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                            Dict -> case fObjDict @_ @_ @g @hom @hom @b of
                                Dict -> case evalEndoSpecWith @b dMid beta of
                                    Reveal bb Refl -> case evalEndoSpecWith @a dMid beta of
                                        Reveal ba Refl -> case evalEndoSpecWith @b dF alpha of
                                            Reveal ab Refl -> case evalEndoSpecWith @a dF alpha of
                                                Reveal aa Refl -> case fMapSpec @_ @_ @f @hom @hom k of
                                                    Reveal fk Refl -> case fMapSpec @_ @_ @mid @hom @hom k of
                                                        Reveal mk Refl -> case fMapSpec @_ @_ @g @hom @hom k of
                                                            Reveal gk Refl ->
                                                                pasteNatSquare bb ba ab aa fk mk gk (endoNatWith dF dMid alpha k) (endoNatWith dMid dG beta k)

endoNatWhiskerL ::
    forall {obj} {hom :: obj -> obj -> Type} {kF :: Type} {f1 :: Type} {g1 :: Type} {a :: obj} {b :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    Dict (GenFunctor (CompF kF f1 hom) hom hom) ->
    Dict (GenFunctor (CompF kF g1 hom) hom hom) ->
    foreach (alpha :: EndoCat hom f1 g1) ->
    foreach (m :: hom a b) ->
    EqMor
        hom
        (EObj kF (EObj f1 a))
        (EObj kF (EObj g1 b))
        (CompMor hom (EObj kF (EObj f1 a)) (EObj kF (EObj f1 b)) (EObj kF (EObj g1 b)) (FMap kF hom hom (EObj f1 b) (EObj g1 b) (EvalEndoComp alpha b)) (FMap kF hom hom (EObj f1 a) (EObj f1 b) (FMap f1 hom hom a b m)))
        (CompMor hom (EObj kF (EObj f1 a)) (EObj kF (EObj g1 a)) (EObj kF (EObj g1 b)) (FMap kF hom hom (EObj g1 a) (EObj g1 b) (FMap g1 hom hom a b m)) (FMap kF hom hom (EObj f1 a) (EObj g1 a) (EvalEndoComp alpha a)))
endoNatWhiskerL Dict Dict alpha m =
    case fExtraDict @_ @_ @(CompF kF f1 hom) @hom @hom of
        Dict -> case fExtraDict @_ @_ @(CompF kF g1 hom) @hom @hom of
            Dict -> case fObjDict @_ @_ @f1 @hom @hom @a of
                Dict -> case fObjDict @_ @_ @f1 @hom @hom @b of
                    Dict -> case fObjDict @_ @_ @g1 @hom @hom @a of
                        Dict -> case fObjDict @_ @_ @g1 @hom @hom @b of
                            Dict -> case fObjDict @_ @_ @kF @hom @hom @(EObj f1 a) of
                                Dict -> case fObjDict @_ @_ @kF @hom @hom @(EObj g1 b) of
                                    Dict -> case evalEndoSpecWith @b Dict alpha of
                                        Reveal ab Refl -> case evalEndoSpecWith @a Dict alpha of
                                            Reveal aa Refl -> case fMapSpec @_ @_ @f1 @hom @hom m of
                                                Reveal fm Refl -> case fMapSpec @_ @_ @g1 @hom @hom m of
                                                    Reveal gm Refl -> case compSpec @_ @hom ab fm of
                                                        Reveal ab_fm Refl -> case compSpec @_ @hom gm aa of
                                                            Reveal gm_aa Refl ->
                                                                eqSym (fMapComp @_ @_ @kF @hom @hom ab fm)
                                                                    ~== fMapCong @_ @_ @kF @hom @hom ab_fm gm_aa (endoNatWith Dict Dict alpha m)
                                                                    ~== fMapComp @_ @_ @kF @hom @hom gm aa

endoNatWhiskerR ::
    forall {obj} {hom :: obj -> obj -> Type} {kF :: Type} {f1 :: Type} {g1 :: Type} {a :: obj} {b :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    Dict (GenFunctor (CompF f1 kF hom) hom hom) ->
    Dict (GenFunctor (CompF g1 kF hom) hom hom) ->
    foreach (beta :: EndoCat hom f1 g1) ->
    foreach (m :: hom a b) ->
    EqMor
        hom
        (EObj f1 (EObj kF a))
        (EObj g1 (EObj kF b))
        (CompMor hom (EObj f1 (EObj kF a)) (EObj f1 (EObj kF b)) (EObj g1 (EObj kF b)) (EvalEndoComp beta (EObj kF b)) (FMap f1 hom hom (EObj kF a) (EObj kF b) (FMap kF hom hom a b m)))
        (CompMor hom (EObj f1 (EObj kF a)) (EObj g1 (EObj kF a)) (EObj g1 (EObj kF b)) (FMap g1 hom hom (EObj kF a) (EObj kF b) (FMap kF hom hom a b m)) (EvalEndoComp beta (EObj kF a)))
endoNatWhiskerR Dict Dict beta m =
    case fExtraDict @_ @_ @(CompF f1 kF hom) @hom @hom of
        Dict -> case fExtraDict @_ @_ @(CompF g1 kF hom) @hom @hom of
            Dict -> case fObjDict @_ @_ @kF @hom @hom @a of
                Dict -> case fObjDict @_ @_ @kF @hom @hom @b of
                    Dict -> case fMapSpec @_ @_ @kF @hom @hom m of
                        Reveal km Refl -> endoNatWith Dict Dict beta km

endoNatWith ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type} {a :: obj} {b :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    Dict (GenFunctor f hom hom) ->
    Dict (GenFunctor g hom hom) ->
    foreach (m :: EndoCat hom f g) ->
    foreach (k :: hom a b) ->
    EqMor
        hom
        (EObj f a)
        (EObj g b)
        (CompMor hom (EObj f a) (EObj f b) (EObj g b) (EvalEndoComp m b) (FMap f hom hom a b k))
        (CompMor hom (EObj f a) (EObj g a) (EObj g b) (FMap g hom hom a b k) (EvalEndoComp m a))
endoNatWith Dict _ EndoId k = endoIdCompNat @f k
endoNatWith dF dG (EndoComp beta alpha) k = endoNatComp dF dG beta alpha k
endoNatWith _ _ (EndoBase (MkGenNatTrans _ nat)) k = nat k
endoNatWith dF dG (EndoWhiskerL alpha) k = endoNatWhiskerL dF dG alpha k
endoNatWith dF dG (EndoWhiskerR beta) k = endoNatWhiskerR dF dG beta k
endoNatWith _ Dict EndoLeftUnitor k = endoIdCompNat @g k
endoNatWith Dict _ EndoLeftUnitorInv k = endoIdCompNat @f k
endoNatWith _ Dict EndoRightUnitor k = endoIdCompNat @g k
endoNatWith Dict _ EndoRightUnitorInv k = endoIdCompNat @f k
endoNatWith _ Dict EndoAssoc k = endoIdCompNat @g k
endoNatWith Dict _ EndoAssocInv k = endoIdCompNat @f k

-- | Naturality square satisfied by every morphism in 'EndoCat'.
endoMorNaturality ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type} {a :: obj} {b :: obj}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom, CatObj hom a, CatObj hom b) =>
    foreach (m :: EndoCat hom f g) ->
    foreach (k :: hom a b) ->
    EqMor
        hom
        (EObj f a)
        (EObj g b)
        (CompMor hom (EObj f a) (EObj f b) (EObj g b) (EvalEndoComp m b) (FMap f hom hom a b k))
        (CompMor hom (EObj f a) (EObj g a) (EObj g b) (FMap g hom hom a b k) (EvalEndoComp m a))
endoMorNaturality = endoNatWith Dict Dict

-- | Pointwise morphism equivalence in the endofunctor category 'EndoCat'.
data EndoCatEq
    (hom :: obj -> obj -> Type)
    (f :: Type)
    (g :: Type)
    (m1 :: EndoCat hom f g)
    (m2 :: EndoCat hom f g)
    where
    MkEndoCatEq ::
        forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type}
               {m1 :: EndoCat hom f g}
               {m2 :: EndoCat hom f g}.
        ( forall (a :: obj).
          (CatObj hom a) =>
          EqMor hom (EObj f a) (EObj g a) (EvalEndoComp m1 a) (EvalEndoComp m2 a)
        ) ->
        EndoCatEq hom f g m1 m2

type instance CatObj (EndoCat hom) f = GenFunctor f hom hom
type instance MorEq (EndoCat hom) f g m1 m2 = EndoCatEq hom f g m1 m2
type instance IdMor (EndoCat hom) f = EndoId @f
type instance CompMor (EndoCat hom) f g h beta alpha = EndoComp beta alpha

endoEqRefl ::
    forall {obj} (hom :: obj -> obj -> Type) {f :: Type} {g :: Type} {m :: EndoCat hom f g}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom) =>
    EqMor (EndoCat hom) f g m m
endoEqRefl =
    MkEqMor
        ( MkEndoCatEq
            ( \ @a -> case fObjDict @_ @_ @f @hom @hom @a of
                Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                    Dict -> eqRefl
            )
        )

endoEqSym ::
    forall {obj} (hom :: obj -> obj -> Type) {f :: Type} {g :: Type} {m1 :: EndoCat hom f g} {m2 :: EndoCat hom f g}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom) =>
    EqMor (EndoCat hom) f g m1 m2 ->
    EqMor (EndoCat hom) f g m2 m1
endoEqSym (MkEqMor (MkEndoCatEq e)) =
    MkEqMor
        ( MkEndoCatEq
            ( \ @a -> case fObjDict @_ @_ @f @hom @hom @a of
                Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                    Dict -> eqSym (e @a)
            )
        )

endoEqTrans ::
    forall {obj} (hom :: obj -> obj -> Type) {f :: Type} {g :: Type}
           {m1 :: EndoCat hom f g} {m2 :: EndoCat hom f g} {m3 :: EndoCat hom f g}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom) =>
    EqMor (EndoCat hom) f g m1 m2 ->
    EqMor (EndoCat hom) f g m2 m3 ->
    EqMor (EndoCat hom) f g m1 m3
endoEqTrans (MkEqMor (MkEndoCatEq e1)) (MkEqMor (MkEndoCatEq e2)) =
    MkEqMor
        ( MkEndoCatEq
            ( \ @a -> case fObjDict @_ @_ @f @hom @hom @a of
                Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                    Dict -> eqTrans (e1 @a) (e2 @a)
            )
        )

endoCompCong ::
    forall {obj} (hom :: obj -> obj -> Type) {f :: Type} {g :: Type} {h :: Type}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom, GenFunctor h hom hom) =>
    foreach (b1 :: EndoCat hom g h) ->
    foreach (b2 :: EndoCat hom g h) ->
    foreach (a1 :: EndoCat hom f g) ->
    foreach (a2 :: EndoCat hom f g) ->
    EqMor (EndoCat hom) g h b1 b2 ->
    EqMor (EndoCat hom) f g a1 a2 ->
    EqMor (EndoCat hom) f h (EndoComp b1 a1) (EndoComp b2 a2)
endoCompCong b1 b2 a1 a2 (MkEqMor (MkEndoCatEq eqB)) (MkEqMor (MkEndoCatEq eqA)) =
    MkEqMor
        ( MkEndoCatEq
            ( \ @a -> case fObjDict @_ @_ @f @hom @hom @a of
                Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                    Dict -> case fObjDict @_ @_ @h @hom @hom @a of
                        Dict -> case evalEndoSpec @a b1 of
                            Reveal rb1 Refl -> case evalEndoSpec @a b2 of
                                Reveal rb2 Refl -> case evalEndoSpec @a a1 of
                                    Reveal ra1 Refl -> case evalEndoSpec @a a2 of
                                        Reveal ra2 Refl -> compCong rb1 rb2 ra1 ra2 (eqB @a) (eqA @a)
            )
        )

endoIdLeft ::
    forall {obj} (hom :: obj -> obj -> Type) {f :: Type} {g :: Type}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom) =>
    foreach (m :: EndoCat hom f g) ->
    EqMor (EndoCat hom) f g (EndoComp (EndoId @g) m) m
endoIdLeft m =
    MkEqMor
        ( MkEndoCatEq
            ( \ @a -> case fObjDict @_ @_ @f @hom @hom @a of
                Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                    Dict -> case evalEndoSpec @a m of
                        Reveal rm Refl -> idLeftE rm
            )
        )

endoIdRight ::
    forall {obj} (hom :: obj -> obj -> Type) {f :: Type} {g :: Type}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom) =>
    foreach (m :: EndoCat hom f g) ->
    EqMor (EndoCat hom) f g (EndoComp m (EndoId @f)) m
endoIdRight m =
    MkEqMor
        ( MkEndoCatEq
            ( \ @a -> case fObjDict @_ @_ @f @hom @hom @a of
                Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                    Dict -> case evalEndoSpec @a m of
                        Reveal rm Refl -> idRightE rm
            )
        )

endoCompAssoc ::
    forall {obj} (hom :: obj -> obj -> Type) {f :: Type} {g :: Type} {h :: Type} {k :: Type}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom, GenFunctor h hom hom, GenFunctor k hom hom) =>
    foreach (m3 :: EndoCat hom h k) ->
    foreach (m2 :: EndoCat hom g h) ->
    foreach (m1 :: EndoCat hom f g) ->
    EqMor (EndoCat hom) f k (EndoComp (EndoComp m3 m2) m1) (EndoComp m3 (EndoComp m2 m1))
endoCompAssoc m3 m2 m1 =
    MkEqMor
        ( MkEndoCatEq
            ( \ @a -> case fObjDict @_ @_ @f @hom @hom @a of
                Dict -> case fObjDict @_ @_ @g @hom @hom @a of
                    Dict -> case fObjDict @_ @_ @h @hom @hom @a of
                        Dict -> case fObjDict @_ @_ @k @hom @hom @a of
                            Dict -> case evalEndoSpec @a m3 of
                                Reveal r3 Refl -> case evalEndoSpec @a m2 of
                                    Reveal r2 Refl -> case evalEndoSpec @a m1 of
                                        Reveal r1 Refl -> compAssocE r3 r2 r1
            )
        )

instance (GenCat hom) => GenCat (EndoCat hom) where
    idSpec = Reveal EndoId Refl
    compSpec beta alpha = Reveal (EndoComp beta alpha) Refl
    eqRefl = endoEqRefl @hom
    eqSym = endoEqSym @hom
    eqTrans = endoEqTrans @hom
    compCong = endoCompCong @hom
    idLeftE = endoIdLeft @hom
    idRightE = endoIdRight @hom
    compAssocE = endoCompAssoc @hom

instance (GenCat hom) => PropagatesObj (EndoCat hom) where
    domObj = endoDomObj Dict
    codObj = endoCodObj Dict

-- ---------------------------------------------------------------------------
-- MonoidalCategory instance on EndoCat hom
-- ---------------------------------------------------------------------------

type instance MonUnit (EndoCat hom) = IdF
type instance TensorObj (EndoCat hom) g f = CompF g f hom
type instance TensorMor (EndoCat hom) h k f g beta alpha = EndoHComp beta alpha
type instance LeftUnitor (EndoCat hom) f = EndoLeftUnitor @f
type instance LeftUnitorInv (EndoCat hom) f = EndoLeftUnitorInv @f
type instance RightUnitor (EndoCat hom) f = EndoRightUnitor @f
type instance RightUnitorInv (EndoCat hom) f = EndoRightUnitorInv @f
type instance Associator (EndoCat hom) h g f = EndoAssoc @h @g @f
type instance AssociatorInv (EndoCat hom) h g f = EndoAssocInv @h @g @f

endoTensorCongAt ::
    forall {obj} {hom :: obj -> obj -> Type} {h :: Type} {k :: Type} {f :: Type} {g :: Type} (a :: obj).
    (GenCat hom, GenFunctor h hom hom, GenFunctor k hom hom, GenFunctor f hom hom, GenFunctor g hom hom, CatObj hom a) =>
    foreach (b1 :: EndoCat hom h k) ->
    foreach (b2 :: EndoCat hom h k) ->
    foreach (a1 :: EndoCat hom f g) ->
    foreach (a2 :: EndoCat hom f g) ->
    EqMor hom (EObj h (EObj g a)) (EObj k (EObj g a)) (EvalEndoComp b1 (EObj g a)) (EvalEndoComp b2 (EObj g a)) ->
    EqMor hom (EObj f a) (EObj g a) (EvalEndoComp a1 a) (EvalEndoComp a2 a) ->
    EqMor
        hom
        (EObj h (EObj f a))
        (EObj k (EObj g a))
        (CompMor hom (EObj h (EObj f a)) (EObj h (EObj g a)) (EObj k (EObj g a)) (EvalEndoComp b1 (EObj g a)) (FMap h hom hom (EObj f a) (EObj g a) (EvalEndoComp a1 a)))
        (CompMor hom (EObj h (EObj f a)) (EObj h (EObj g a)) (EObj k (EObj g a)) (EvalEndoComp b2 (EObj g a)) (FMap h hom hom (EObj f a) (EObj g a) (EvalEndoComp a2 a)))
endoTensorCongAt b1 b2 a1 a2 eqB eqA =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> case fObjDict @_ @_ @g @hom @hom @a of
            Dict -> case fObjDict @_ @_ @h @hom @hom @(EObj f a) of
                Dict -> case fObjDict @_ @_ @h @hom @hom @(EObj g a) of
                    Dict -> case fObjDict @_ @_ @k @hom @hom @(EObj g a) of
                        Dict -> case evalEndoSpec @(EObj g a) b1 of
                            Reveal rb1 Refl -> case evalEndoSpec @(EObj g a) b2 of
                                Reveal rb2 Refl -> case evalEndoSpec @a a1 of
                                    Reveal ra1 Refl -> case evalEndoSpec @a a2 of
                                        Reveal ra2 Refl -> case fMapSpec @_ @_ @h @hom @hom ra1 of
                                            Reveal hra1 Refl -> case fMapSpec @_ @_ @h @hom @hom ra2 of
                                                Reveal hra2 Refl ->
                                                    compCong rb1 rb2 hra1 hra2 eqB (fMapCong @_ @_ @h @hom @hom ra1 ra2 eqA)

idLeftOfFMapId ::
    forall {obj} {hom :: obj -> obj -> Type} (g :: Type) (x :: obj).
    (GenCat hom, GenFunctor g hom hom, CatObj hom x) =>
    EqMor
        hom
        (EObj g x)
        (EObj g x)
        (CompMor hom (EObj g x) (EObj g x) (EObj g x) (IdMor hom (EObj g x)) (FMap g hom hom x x (IdMor hom x)))
        (IdMor hom (EObj g x))
idLeftOfFMapId =
    case fObjDict @_ @_ @g @hom @hom @x of
        Dict -> case idSpec @_ @hom @x of
            Reveal idX Refl -> case fMapSpec @_ @_ @g @hom @hom idX of
                Reveal gId Refl -> idLeftE gId ~== fMapId @_ @_ @g @hom @hom @x

endoTensorIdAt ::
    forall {obj} {hom :: obj -> obj -> Type} (g :: Type) (f :: Type) (a :: obj).
    (GenCat hom, GenFunctor g hom hom, GenFunctor f hom hom, CatObj hom a) =>
    EqMor
        hom
        (EObj g (EObj f a))
        (EObj g (EObj f a))
        (CompMor hom (EObj g (EObj f a)) (EObj g (EObj f a)) (EObj g (EObj f a)) (IdMor hom (EObj g (EObj f a))) (FMap g hom hom (EObj f a) (EObj f a) (IdMor hom (EObj f a))))
        (IdMor hom (EObj g (EObj f a)))
endoTensorIdAt =
    case fObjDict @_ @_ @f @hom @hom @a of
        Dict -> idLeftOfFMapId @g @(EObj f a)

endoTensorCompStep ::
    forall {obj} {hom :: obj -> obj -> Type} (h1 :: Type) (h2 :: Type) (h3 :: Type) (f1 :: Type) (f2 :: Type) (f3 :: Type) (a :: obj).
    ( GenCat hom
    , GenFunctor h1 hom hom
    , GenFunctor h2 hom hom
    , GenFunctor h3 hom hom
    , GenFunctor f1 hom hom
    , GenFunctor f2 hom hom
    , GenFunctor f3 hom hom
    , CatObj hom a
    , CatObj hom (EObj f1 a)
    , CatObj hom (EObj f2 a)
    , CatObj hom (EObj f3 a)
    , CatObj hom (EObj h1 (EObj f1 a))
    , CatObj hom (EObj h1 (EObj f2 a))
    , CatObj hom (EObj h1 (EObj f3 a))
    , CatObj hom (EObj h2 (EObj f2 a))
    , CatObj hom (EObj h2 (EObj f3 a))
    , CatObj hom (EObj h3 (EObj f3 a))
    ) =>
    foreach (b2c :: hom (EObj h2 (EObj f3 a)) (EObj h3 (EObj f3 a))) ->
    foreach (b1 :: EndoCat hom h1 h2) ->
    foreach (b1f3 :: hom (EObj h1 (EObj f3 a)) (EObj h2 (EObj f3 a))) ->
    EvalEndoComp b1 (EObj f3 a) :~: b1f3 ->
    foreach (b1f2 :: hom (EObj h1 (EObj f2 a)) (EObj h2 (EObj f2 a))) ->
    EvalEndoComp b1 (EObj f2 a) :~: b1f2 ->
    foreach (a2c :: hom (EObj f2 a) (EObj f3 a)) ->
    foreach (a1c :: hom (EObj f1 a) (EObj f2 a)) ->
    EqMor
        hom
        (EObj h1 (EObj f1 a))
        (EObj h3 (EObj f3 a))
        ( CompMor
            hom
            (EObj h1 (EObj f1 a))
            (EObj h1 (EObj f3 a))
            (EObj h3 (EObj f3 a))
            (CompMor hom (EObj h1 (EObj f3 a)) (EObj h2 (EObj f3 a)) (EObj h3 (EObj f3 a)) b2c (EvalEndoComp b1 (EObj f3 a)))
            (FMap h1 hom hom (EObj f1 a) (EObj f3 a) (CompMor hom (EObj f1 a) (EObj f2 a) (EObj f3 a) a2c a1c))
        )
        ( CompMor
            hom
            (EObj h1 (EObj f1 a))
            (EObj h2 (EObj f2 a))
            (EObj h3 (EObj f3 a))
            (CompMor hom (EObj h2 (EObj f2 a)) (EObj h2 (EObj f3 a)) (EObj h3 (EObj f3 a)) b2c (FMap h2 hom hom (EObj f2 a) (EObj f3 a) a2c))
            (CompMor hom (EObj h1 (EObj f1 a)) (EObj h1 (EObj f2 a)) (EObj h2 (EObj f2 a)) (EvalEndoComp b1 (EObj f2 a)) (FMap h1 hom hom (EObj f1 a) (EObj f2 a) a1c))
        )
endoTensorCompStep b2c b1 b1f3 Refl b1f2 Refl a2c a1c =
    case compSpec @_ @hom b2c b1f3 of
        Reveal b2b1 Refl -> case fMapSpec @_ @_ @h1 @hom @hom a2c of
            Reveal h1a2 Refl -> case fMapSpec @_ @_ @h1 @hom @hom a1c of
                Reveal h1a1 Refl -> case fMapSpec @_ @_ @h2 @hom @hom a2c of
                    Reveal h2a2 Refl -> case compSpec @_ @hom b1f3 h1a2 of
                        Reveal lhsMid Refl -> case compSpec @_ @hom h2a2 b1f2 of
                            Reveal rhsMid Refl -> case compSpec @_ @hom b2b1 h1a2 of
                                Reveal lhsOuter Refl -> case compSpec @_ @hom b2c h2a2 of
                                    Reveal b2h2a2 Refl -> case compSpec @_ @hom b2h2a2 b1f2 of
                                        Reveal rhsOuter Refl ->
                                            compCongRFMapComp @h1 b2b1 a2c a1c
                                                ~== eqSym (compAssocE b2b1 h1a2 h1a1)
                                                ~== compCongL
                                                    lhsOuter
                                                    rhsOuter
                                                    h1a1
                                                    ( compAssocE b2c b1f3 h1a2
                                                        ~== compCongR b2c lhsMid rhsMid (endoMorNaturality b1 a2c)
                                                        ~== eqSym (compAssocE b2c h2a2 b1f2)
                                                    )
                                                ~== compAssocE b2h2a2 b1f2 h1a1

endoTensorCompAt ::
    forall {obj} {hom :: obj -> obj -> Type} {h1 :: Type} {h2 :: Type} {h3 :: Type} {f1 :: Type} {f2 :: Type} {f3 :: Type} (a :: obj).
    ( GenCat hom
    , GenFunctor h1 hom hom
    , GenFunctor h2 hom hom
    , GenFunctor h3 hom hom
    , GenFunctor f1 hom hom
    , GenFunctor f2 hom hom
    , GenFunctor f3 hom hom
    , CatObj hom a
    ) =>
    foreach (b2 :: EndoCat hom h2 h3) ->
    foreach (b1 :: EndoCat hom h1 h2) ->
    foreach (a2 :: EndoCat hom f2 f3) ->
    foreach (a1 :: EndoCat hom f1 f2) ->
    EqMor
        hom
        (EObj h1 (EObj f1 a))
        (EObj h3 (EObj f3 a))
        (EvalEndoComp (EndoHComp (EndoComp b2 b1) (EndoComp a2 a1)) a)
        (EvalEndoComp (EndoComp (EndoHComp b2 a2) (EndoHComp b1 a1)) a)
endoTensorCompAt b2 b1 a2 a1 =
    case fObjDict @_ @_ @f1 @hom @hom @a of
        Dict -> case fObjDict @_ @_ @f2 @hom @hom @a of
            Dict -> case fObjDict @_ @_ @f3 @hom @hom @a of
                Dict -> case fObjDict @_ @_ @h1 @hom @hom @(EObj f1 a) of
                    Dict -> case fObjDict @_ @_ @h1 @hom @hom @(EObj f2 a) of
                        Dict -> case fObjDict @_ @_ @h1 @hom @hom @(EObj f3 a) of
                            Dict -> case fObjDict @_ @_ @h2 @hom @hom @(EObj f2 a) of
                                Dict -> case fObjDict @_ @_ @h2 @hom @hom @(EObj f3 a) of
                                    Dict -> case fObjDict @_ @_ @h3 @hom @hom @(EObj f3 a) of
                                        Dict -> case evalEndoSpec @(EObj f3 a) b2 of
                                            Reveal b2c Refl -> case evalEndoSpec @(EObj f3 a) b1 of
                                                Reveal b1f3 eq1 -> case evalEndoSpec @(EObj f2 a) b1 of
                                                    Reveal b1f2 eq2 -> case evalEndoSpec @a a2 of
                                                        Reveal a2c Refl -> case evalEndoSpec @a a1 of
                                                            Reveal a1c Refl ->
                                                                endoTensorCompStep @h1 @h2 @h3 @f1 @f2 @f3 @a b2c b1 b1f3 eq1 b1f2 eq2 a2c a1c

endoIdIsoProof ::
    forall {obj} {hom :: obj -> obj -> Type} {x :: obj}.
    (GenCat hom, CatObj hom x) =>
    EqMor hom x x (CompMor hom x x x (IdMor hom x) (IdMor hom x)) (IdMor hom x)
endoIdIsoProof = case idSpec @_ @hom @x of
    Reveal ix Refl -> idLeftE ix

endoTriangleAt ::
    forall {obj} {hom :: obj -> obj -> Type} (f :: Type) (g :: Type) (a :: obj).
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom, CatObj hom a) =>
    EqMor
        hom
        (EObj f (EObj g a))
        (EObj f (EObj g a))
        ( CompMor
            hom
            (EObj f (EObj g a))
            (EObj f (EObj g a))
            (EObj f (EObj g a))
            (CompMor hom (EObj f (EObj g a)) (EObj f (EObj g a)) (EObj f (EObj g a)) (IdMor hom (EObj f (EObj g a))) (FMap f hom hom (EObj g a) (EObj g a) (IdMor hom (EObj g a))))
            (IdMor hom (EObj f (EObj g a)))
        )
        ( CompMor
            hom
            (EObj f (EObj g a))
            (EObj f (EObj g a))
            (EObj f (EObj g a))
            (IdMor hom (EObj f (EObj g a)))
            (FMap f hom hom (EObj g a) (EObj g a) (IdMor hom (EObj g a)))
        )
endoTriangleAt =
    case fObjDict @_ @_ @g @hom @hom @a of
        Dict -> case fObjDict @_ @_ @f @hom @hom @(EObj g a) of
            Dict -> case idSpec @_ @hom @(EObj g a) of
                Reveal idGa Refl -> case idSpec @_ @hom @(EObj f (EObj g a)) of
                    Reveal idFga Refl -> case fMapSpec @_ @_ @f @hom @hom idGa of
                        Reveal fIdGa Refl -> case compSpec @_ @hom idFga fIdGa of
                            Reveal lhs Refl -> idRightE lhs

endoIdCompSelfEq ::
    forall {obj} {hom :: obj -> obj -> Type} {x :: obj}.
    (GenCat hom, CatObj hom x) =>
    foreach (f1 :: hom x x) ->
    foreach (f2 :: hom x x) ->
    EqMor hom x x f1 (IdMor hom x) ->
    EqMor hom x x f2 (IdMor hom x) ->
    EqMor hom x x (CompMor hom x x x f1 f2) (IdMor hom x)
endoIdCompSelfEq f1 f2 eq1 eq2 =
    case idSpec @_ @hom @x of
        Reveal ix Refl -> compCong f1 ix f2 ix eq1 eq2 ~== idLeftE ix

endoIdLiftEq ::
    forall {obj} {hom :: obj -> obj -> Type} {x :: obj}.
    (GenCat hom, CatObj hom x) =>
    foreach (f :: hom x x) ->
    EqMor hom x x f (IdMor hom x) ->
    EqMor hom x x (CompMor hom x x x (IdMor hom x) f) (IdMor hom x)
endoIdLiftEq f eqF = idLeftE f ~== eqF

endoPentagonAt ::
    forall {obj} {hom :: obj -> obj -> Type} (f1 :: Type) (f2 :: Type) (f3 :: Type) (f4 :: Type) (a :: obj).
    (GenCat hom, GenFunctor f1 hom hom, GenFunctor f2 hom hom, GenFunctor f3 hom hom, GenFunctor f4 hom hom, CatObj hom a) =>
    EqMor
        hom
        (EObj f1 (EObj f2 (EObj f3 (EObj f4 a))))
        (EObj f1 (EObj f2 (EObj f3 (EObj f4 a))))
        (EvalEndoComp (EndoComp (EndoAssoc @f1 @f2 @(CompF f3 f4 hom)) (EndoAssoc @(CompF f1 f2 hom) @f3 @f4)) a)
        (EvalEndoComp (EndoComp (EndoHComp (EndoId @f1) (EndoAssoc @f2 @f3 @f4)) (EndoComp (EndoAssoc @f1 @(CompF f2 f3 hom) @f4) (EndoHComp (EndoAssoc @f1 @f2 @f3) (EndoId @f4)))) a)
endoPentagonAt =
    case fObjDict @_ @_ @f4 @hom @hom @a of
        Dict -> case fObjDict @_ @_ @f3 @hom @hom @(EObj f4 a) of
            Dict -> case fObjDict @_ @_ @f2 @hom @hom @(EObj f3 (EObj f4 a)) of
                Dict -> case fObjDict @_ @_ @f1 @hom @hom @(EObj f2 (EObj f3 (EObj f4 a))) of
                    Dict -> case idSpec @_ @hom @(EObj f4 a) of
                        Reveal id4 Refl -> case idSpec @_ @hom @(EObj f2 (EObj f3 (EObj f4 a))) of
                            Reveal id234 Refl -> case idSpec @_ @hom @(EObj f1 (EObj f2 (EObj f3 (EObj f4 a)))) of
                                Reveal id1234 Refl -> case fMapSpec @_ @_ @f1 @hom @hom id234 of
                                    Reveal f1Id Refl -> case fMapSpec @_ @_ @(CompF (CompF f1 f2 hom) f3 hom) @hom @hom id4 of
                                        Reveal f123Id Refl -> case compSpec @_ @hom id1234 f1Id of
                                            Reveal step1 Refl -> case compSpec @_ @hom id1234 f123Id of
                                                Reveal step3 Refl -> case compSpec @_ @hom id1234 step3 of
                                                    Reveal step23 Refl ->
                                                        idLeftE id1234
                                                            ~== eqSym
                                                                ( endoIdCompSelfEq
                                                                    step1
                                                                    step23
                                                                    (endoIdLiftEq f1Id (fMapId @_ @_ @f1 @hom @hom @(EObj f2 (EObj f3 (EObj f4 a)))))
                                                                    (endoIdLiftEq step3 (endoIdLiftEq f123Id (fMapId @_ @_ @(CompF (CompF f1 f2 hom) f3 hom) @hom @hom @(EObj f4 a))))
                                                                )

endoTensorCong ::
    forall {obj} (hom :: obj -> obj -> Type) {h :: Type} {k :: Type} {f :: Type} {g :: Type}.
    (GenCat hom, GenFunctor h hom hom, GenFunctor k hom hom, GenFunctor f hom hom, GenFunctor g hom hom) =>
    foreach (b1 :: EndoCat hom h k) ->
    foreach (b2 :: EndoCat hom h k) ->
    foreach (a1 :: EndoCat hom f g) ->
    foreach (a2 :: EndoCat hom f g) ->
    EqMor (EndoCat hom) h k b1 b2 ->
    EqMor (EndoCat hom) f g a1 a2 ->
    EqMor (EndoCat hom) (CompF h f hom) (CompF k g hom) (EndoHComp b1 a1) (EndoHComp b2 a2)
endoTensorCong b1 b2 a1 a2 (MkEqMor (MkEndoCatEq eqB)) (MkEqMor (MkEndoCatEq eqA)) =
    MkEqMor
        ( MkEndoCatEq
            ( \ @a -> case fObjDict @_ @_ @g @hom @hom @a of
                Dict -> endoTensorCongAt @a b1 b2 a1 a2 (eqB @(EObj g a)) (eqA @a)
            )
        )

instance (GenCat hom) => MonoidalCategory (EndoCat hom) where
    monUnitObj = Dict
    tensorObjDict = Dict
    tensorMorSpec = endoHComp
    tensorCong = endoTensorCong @hom
    tensorId @g @f = MkEqMor (MkEndoCatEq (\ @a -> endoTensorIdAt @g @f @a))
    tensorComp b2 b1 a2 a1 = MkEqMor (MkEndoCatEq (\ @a -> endoTensorCompAt @a b2 b1 a2 a1))
    leftUnitorSpec = Reveal EndoLeftUnitor Refl
    leftUnitorInvSpec = Reveal EndoLeftUnitorInv Refl
    leftUnitorIso @f =
        MkIsGenCatIso
            (MkEqMor (MkEndoCatEq (\ @a -> case fObjDict @_ @_ @f @hom @hom @a of Dict -> endoIdIsoProof)))
            (MkEqMor (MkEndoCatEq (\ @a -> case fObjDict @_ @_ @f @hom @hom @a of Dict -> endoIdIsoProof)))
    rightUnitorSpec = Reveal EndoRightUnitor Refl
    rightUnitorInvSpec = Reveal EndoRightUnitorInv Refl
    rightUnitorIso @f =
        MkIsGenCatIso
            (MkEqMor (MkEndoCatEq (\ @a -> case fObjDict @_ @_ @f @hom @hom @a of Dict -> endoIdIsoProof)))
            (MkEqMor (MkEndoCatEq (\ @a -> case fObjDict @_ @_ @f @hom @hom @a of Dict -> endoIdIsoProof)))
    associatorSpec = Reveal EndoAssoc Refl
    associatorInvSpec = Reveal EndoAssocInv Refl
    associatorIso @h @g @f =
        MkIsGenCatIso
            ( MkEqMor
                ( MkEndoCatEq
                    ( \ @a -> case fObjDict @_ @_ @(CompF (CompF h g hom) f hom) @hom @hom @a of
                        Dict -> endoIdIsoProof
                    )
                )
            )
            ( MkEqMor
                ( MkEndoCatEq
                    ( \ @a -> case fObjDict @_ @_ @(CompF h (CompF g f hom) hom) @hom @hom @a of
                        Dict -> endoIdIsoProof
                    )
                )
            )
    monoidalTriangle @f @g = MkEqMor (MkEndoCatEq (\ @a -> endoTriangleAt @f @g @a))
    monoidalPentagon @f1 @f2 @f3 @f4 = MkEqMor (MkEndoCatEq (\ @a -> endoPentagonAt @f1 @f2 @f3 @f4 @a))

-- ---------------------------------------------------------------------------
-- Theorem: A monad is a monoid in the category of endofunctors
-- ---------------------------------------------------------------------------

-- | Natural transformation tag induced by any morphism @m@ in @EndoCat hom@.
data EndoMorNT (hom :: obj -> obj -> Type) (f :: Type) (g :: Type) (m :: EndoCat hom f g)

type instance NtComp (EndoMorNT hom f g m) hom hom f g a = EvalEndoComp m a

-- | Convert any morphism in @EndoCat hom@ into a 'GenNatTrans'.
endoMorToNatTrans ::
    forall {obj} {hom :: obj -> obj -> Type} {f :: Type} {g :: Type}.
    (GenCat hom, GenFunctor f hom hom, GenFunctor g hom hom) =>
    foreach (m :: EndoCat hom f g) ->
    GenNatTrans (EndoMorNT hom f g m) hom hom f g
endoMorToNatTrans m =
    MkGenNatTrans
        (\ @a -> evalEndoSpec @a m)
        (\ @_ @_ k -> endoMorNaturality m k)

-- | A monoid object in @EndoCat hom@ whose unit and multiplication evaluate
-- pointwise to @etaTag@ and @muTag@.
data EndoMonoid (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) where
    MkEndoMonoid ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type}
               {unit :: EndoCat hom IdF t}
               {mult :: EndoCat hom (CompF t t hom) t}.
        MonoidObject (EndoCat hom) t unit mult ->
        (forall (a :: obj). (CatObj hom a) => EvalEndoComp unit a :~: NtComp etaTag hom hom IdF t a) ->
        (forall (a :: obj). (CatObj hom a) => EvalEndoComp mult a :~: NtComp muTag hom hom (CompF t t hom) t a) ->
        EndoMonoid hom t etaTag muTag

monadToMonoidLeftAt ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a) =>
    GenNatTrans etaTag hom hom IdF t ->
    GenNatTrans muTag hom hom (CompF t t hom) t ->
    EqMor
        hom
        (EObj t a)
        (EObj t a)
        (CompMor hom (EObj t a) (EObj t (EObj t a)) (EObj t a) (NtComp muTag hom hom (CompF t t hom) t a) (NtComp etaTag hom hom IdF t (EObj t a)))
        (IdMor hom (EObj t a)) ->
    EqMor
        hom
        (EObj t a)
        (EObj t a)
        ( CompMor
            hom
            (EObj t a)
            (EObj t (EObj t a))
            (EObj t a)
            (NtComp muTag hom hom (CompF t t hom) t a)
            (CompMor hom (EObj t a) (EObj t a) (EObj t (EObj t a)) (NtComp etaTag hom hom IdF t (EObj t a)) (IdMor hom (EObj t a)))
        )
        (IdMor hom (EObj t a))
monadToMonoidLeftAt (MkGenNatTrans etaC _) (MkGenNatTrans muC _) leftLaw =
    case fObjDict @_ @_ @t @hom @hom @a of
        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
            Dict -> case muC @a of
                Reveal muA Refl -> case etaC @(EObj t a) of
                    Reveal etaTa Refl -> compCongRIdRight muA etaTa ~== leftLaw

monadToMonoidRightAt ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a) =>
    GenNatTrans etaTag hom hom IdF t ->
    GenNatTrans muTag hom hom (CompF t t hom) t ->
    EqMor
        hom
        (EObj t a)
        (EObj t a)
        (CompMor hom (EObj t a) (EObj t (EObj t a)) (EObj t a) (NtComp muTag hom hom (CompF t t hom) t a) (FMap t hom hom a (EObj t a) (NtComp etaTag hom hom IdF t a)))
        (IdMor hom (EObj t a)) ->
    EqMor
        hom
        (EObj t a)
        (EObj t a)
        ( CompMor
            hom
            (EObj t a)
            (EObj t (EObj t a))
            (EObj t a)
            (NtComp muTag hom hom (CompF t t hom) t a)
            (CompMor hom (EObj t a) (EObj t (EObj t a)) (EObj t (EObj t a)) (IdMor hom (EObj t (EObj t a))) (FMap t hom hom a (EObj t a) (NtComp etaTag hom hom IdF t a)))
        )
        (IdMor hom (EObj t a))
monadToMonoidRightAt (MkGenNatTrans etaC _) (MkGenNatTrans muC _) rightLaw =
    case fObjDict @_ @_ @t @hom @hom @a of
        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
            Dict -> case muC @a of
                Reveal muA Refl -> case etaC @a of
                    Reveal etaA Refl -> case fMapSpec @_ @_ @t @hom @hom etaA of
                        Reveal tEtaA Refl -> compCongRIdLeft muA tEtaA ~== rightLaw

monadToMonoidAssocAt ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {muTag :: Type} (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a) =>
    GenNatTrans muTag hom hom (CompF t t hom) t ->
    EqMor
        hom
        (EObj t (EObj t (EObj t a)))
        (EObj t a)
        (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t a) (NtComp muTag hom hom (CompF t t hom) t a) (NtComp muTag hom hom (CompF t t hom) t (EObj t a)))
        (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t a) (NtComp muTag hom hom (CompF t t hom) t a) (FMap t hom hom (EObj t (EObj t a)) (EObj t a) (NtComp muTag hom hom (CompF t t hom) t a))) ->
    EqMor
        hom
        (EObj t (EObj t (EObj t a)))
        (EObj t a)
        ( CompMor
            hom
            (EObj t (EObj t (EObj t a)))
            (EObj t (EObj t a))
            (EObj t a)
            (NtComp muTag hom hom (CompF t t hom) t a)
            (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (NtComp muTag hom hom (CompF t t hom) t (EObj t a)) (FMap t hom hom (EObj t (EObj t a)) (EObj t (EObj t a)) (FMap t hom hom (EObj t a) (EObj t a) (IdMor hom (EObj t a)))))
        )
        ( CompMor
            hom
            (EObj t (EObj t (EObj t a)))
            (EObj t (EObj t (EObj t a)))
            (EObj t a)
            ( CompMor
                hom
                (EObj t (EObj t (EObj t a)))
                (EObj t (EObj t a))
                (EObj t a)
                (NtComp muTag hom hom (CompF t t hom) t a)
                (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t (EObj t a)) (IdMor hom (EObj t (EObj t a))) (FMap t hom hom (EObj t (EObj t a)) (EObj t a) (NtComp muTag hom hom (CompF t t hom) t a)))
            )
            (IdMor hom (EObj t (EObj t (EObj t a))))
        )
ttIdEqProof ::
    forall {obj} {hom :: obj -> obj -> Type} (t :: Type) (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a) =>
    EqMor
        hom
        (EObj t (EObj t (EObj t a)))
        (EObj t (EObj t (EObj t a)))
        (FMap t hom hom (EObj t (EObj t a)) (EObj t (EObj t a)) (FMap t hom hom (EObj t a) (EObj t a) (IdMor hom (EObj t a))))
        (IdMor hom (EObj t (EObj t (EObj t a))))
ttIdEqProof =
    case fObjDict @_ @_ @t @hom @hom @a of
        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
            Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t (EObj t a)) of
                Dict -> case idSpec @_ @hom @(EObj t a) of
                    Reveal idTa Refl -> case idSpec @_ @hom @(EObj t (EObj t a)) of
                        Reveal idTTa Refl -> case fMapSpec @_ @_ @t @hom @hom idTa of
                            Reveal tIdTa Refl ->
                                fMapCong @_ @_ @t @hom @hom tIdTa idTTa (fMapId @_ @_ @t @hom @hom @(EObj t a))
                                    ~== fMapId @_ @_ @t @hom @hom @(EObj t (EObj t a))

monadAssocLhsReduce ::
    forall {obj} {hom :: obj -> obj -> Type} (t :: Type) (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a, CatObj hom (EObj t a), CatObj hom (EObj t (EObj t a)), CatObj hom (EObj t (EObj t (EObj t a)))) =>
    foreach (muA :: hom (EObj t (EObj t a)) (EObj t a)) ->
    foreach (muTa :: hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a))) ->
    EqMor
        hom
        (EObj t (EObj t (EObj t a)))
        (EObj t a)
        (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t a) muA (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) muTa (FMap t hom hom (EObj t (EObj t a)) (EObj t (EObj t a)) (FMap t hom hom (EObj t a) (EObj t a) (IdMor hom (EObj t a))))))
        (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t a) muA muTa)
monadAssocLhsReduce muA muTa =
    case idSpec @_ @hom @(EObj t a) of
        Reveal idTa Refl -> case fMapSpec @_ @_ @t @hom @hom idTa of
            Reveal tIdTa Refl -> case fMapSpec @_ @_ @t @hom @hom tIdTa of
                Reveal ttIdTa Refl -> case compSpec @_ @hom muTa ttIdTa of
                    Reveal muTaTTId Refl -> compCongR muA muTaTTId muTa (compCongRId muTa ttIdTa (ttIdEqProof @t @a))

monadAssocRhsReduce ::
    forall {obj} {hom :: obj -> obj -> Type} (t :: Type) (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a, CatObj hom (EObj t a), CatObj hom (EObj t (EObj t a)), CatObj hom (EObj t (EObj t (EObj t a)))) =>
    foreach (muA :: hom (EObj t (EObj t a)) (EObj t a)) ->
    EqMor
        hom
        (EObj t (EObj t (EObj t a)))
        (EObj t a)
        ( CompMor
            hom
            (EObj t (EObj t (EObj t a)))
            (EObj t (EObj t (EObj t a)))
            (EObj t a)
            (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t a) muA (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t (EObj t a)) (IdMor hom (EObj t (EObj t a))) (FMap t hom hom (EObj t (EObj t a)) (EObj t a) muA)))
            (IdMor hom (EObj t (EObj t (EObj t a))))
        )
        (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t a) muA (FMap t hom hom (EObj t (EObj t a)) (EObj t a) muA))
monadAssocRhsReduce muA =
    case idSpec @_ @hom @(EObj t (EObj t a)) of
        Reveal idTTa Refl -> case fMapSpec @_ @_ @t @hom @hom muA of
            Reveal tMuA Refl -> case compSpec @_ @hom idTTa tMuA of
                Reveal idTMuA Refl -> case compSpec @_ @hom muA idTMuA of
                    Reveal rhsInner Refl -> idRightE rhsInner ~== compCongRIdLeft muA tMuA

monadToMonoidAssocAt (MkGenNatTrans muC _) assocLaw =
    case fObjDict @_ @_ @t @hom @hom @a of
        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
            Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t (EObj t a)) of
                Dict -> case muC @a of
                    Reveal muA Refl -> case muC @(EObj t a) of
                        Reveal muTa Refl ->
                            monadAssocLhsReduce @t @a muA muTa
                                ~== assocLaw
                                ~== eqSym (monadAssocRhsReduce @t @a muA)

buildEndoMonoid ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type}.
    CatMonad hom t etaTag muTag ->
    foreach (u :: EndoCat hom IdF t) ->
    foreach (m :: EndoCat hom (CompF t t hom) t) ->
    (forall (a :: obj). (CatObj hom a) => EvalEndoComp u a :~: NtComp etaTag hom hom IdF t a) ->
    (forall (a :: obj). (CatObj hom a) => EvalEndoComp m a :~: NtComp muTag hom hom (CompF t t hom) t a) ->
    EndoMonoid hom t etaTag muTag
buildEndoMonoid (MkCatMonad eta mu leftLaw rightLaw assocLaw) u m eqU eqM =
    MkEndoMonoid
        ( MkMonoidObject
            (Reveal u Refl)
            (Reveal m Refl)
            ( MkEqMor
                ( MkEndoCatEq
                    ( \ @a -> case fObjDict @_ @_ @t @hom @hom @a of
                        Dict -> case eqU @(EObj t a) of
                            Refl -> case eqM @a of
                                Refl -> monadToMonoidLeftAt @a eta mu (leftLaw @a)
                    )
                )
            )
            ( MkEqMor
                ( MkEndoCatEq
                    ( \ @a -> case eqU @a of
                        Refl -> case eqM @a of
                            Refl -> monadToMonoidRightAt @a eta mu (rightLaw @a)
                    )
                )
            )
            ( MkEqMor
                ( MkEndoCatEq
                    ( \ @a -> case fObjDict @_ @_ @t @hom @hom @a of
                        Dict -> case eqM @a of
                            Refl -> case eqM @(EObj t a) of
                                Refl -> monadToMonoidAssocAt @a mu (assocLaw @a)
                    )
                )
            )
        )
        (\ @a -> eqU @a)
        (\ @a -> eqM @a)

-- | Forward proof: every monad @(t, eta, mu)@ on @hom@ is a monoid object in
-- the monoidal category @EndoCat hom@ of endofunctors on @hom@.
monadToMonoidInEndofunctors ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type}.
    CatMonad hom t etaTag muTag ->
    EndoMonoid hom t etaTag muTag
monadToMonoidInEndofunctors cm@(MkCatMonad eta mu _ _ _) =
    buildEndoMonoid cm (EndoBase eta) (EndoBase mu) (\ @_ -> Refl) (\ @_ -> Refl)

monoidToMonadLeftAt ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a) =>
    foreach (u :: EndoCat hom IdF t) ->
    foreach (m :: EndoCat hom (CompF t t hom) t) ->
    EqMor
        hom
        (EObj t a)
        (EObj t a)
        ( CompMor
            hom
            (EObj t a)
            (EObj t (EObj t a))
            (EObj t a)
            (EvalEndoComp m a)
            (CompMor hom (EObj t a) (EObj t a) (EObj t (EObj t a)) (EvalEndoComp u (EObj t a)) (IdMor hom (EObj t a)))
        )
        (IdMor hom (EObj t a)) ->
    EqMor
        hom
        (EObj t a)
        (EObj t a)
        (CompMor hom (EObj t a) (EObj t (EObj t a)) (EObj t a) (EvalEndoComp m a) (EvalEndoComp u (EObj t a)))
        (IdMor hom (EObj t a))
monoidToMonadLeftAt u m monLeft =
    case fObjDict @_ @_ @t @hom @hom @a of
        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
            Dict -> case evalEndoSpec @a m of
                Reveal ma Refl -> case evalEndoSpec @(EObj t a) u of
                    Reveal uTa Refl -> eqSym (compCongRIdRight ma uTa) ~== monLeft

monoidToMonadRightAt ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a) =>
    foreach (u :: EndoCat hom IdF t) ->
    foreach (m :: EndoCat hom (CompF t t hom) t) ->
    EqMor
        hom
        (EObj t a)
        (EObj t a)
        ( CompMor
            hom
            (EObj t a)
            (EObj t (EObj t a))
            (EObj t a)
            (EvalEndoComp m a)
            (CompMor hom (EObj t a) (EObj t (EObj t a)) (EObj t (EObj t a)) (IdMor hom (EObj t (EObj t a))) (FMap t hom hom a (EObj t a) (EvalEndoComp u a)))
        )
        (IdMor hom (EObj t a)) ->
    EqMor
        hom
        (EObj t a)
        (EObj t a)
        (CompMor hom (EObj t a) (EObj t (EObj t a)) (EObj t a) (EvalEndoComp m a) (FMap t hom hom a (EObj t a) (EvalEndoComp u a)))
        (IdMor hom (EObj t a))
monoidToMonadRightAt u m monRight =
    case fObjDict @_ @_ @t @hom @hom @a of
        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
            Dict -> case evalEndoSpec @a m of
                Reveal ma Refl -> case evalEndoSpec @a u of
                    Reveal ua Refl -> case fMapSpec @_ @_ @t @hom @hom ua of
                        Reveal tUa Refl -> eqSym (compCongRIdLeft ma tUa) ~== monRight

monoidToMonadAssocAt ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} (a :: obj).
    (GenCat hom, GenFunctor t hom hom, CatObj hom a) =>
    foreach (m :: EndoCat hom (CompF t t hom) t) ->
    EqMor
        hom
        (EObj t (EObj t (EObj t a)))
        (EObj t a)
        ( CompMor
            hom
            (EObj t (EObj t (EObj t a)))
            (EObj t (EObj t a))
            (EObj t a)
            (EvalEndoComp m a)
            (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EvalEndoComp m (EObj t a)) (FMap t hom hom (EObj t (EObj t a)) (EObj t (EObj t a)) (FMap t hom hom (EObj t a) (EObj t a) (IdMor hom (EObj t a)))))
        )
        ( CompMor
            hom
            (EObj t (EObj t (EObj t a)))
            (EObj t (EObj t (EObj t a)))
            (EObj t a)
            ( CompMor
                hom
                (EObj t (EObj t (EObj t a)))
                (EObj t (EObj t a))
                (EObj t a)
                (EvalEndoComp m a)
                (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t (EObj t a)) (IdMor hom (EObj t (EObj t a))) (FMap t hom hom (EObj t (EObj t a)) (EObj t a) (EvalEndoComp m a)))
            )
            (IdMor hom (EObj t (EObj t (EObj t a))))
        ) ->
    EqMor
        hom
        (EObj t (EObj t (EObj t a)))
        (EObj t a)
        (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t a) (EvalEndoComp m a) (EvalEndoComp m (EObj t a)))
        (CompMor hom (EObj t (EObj t (EObj t a))) (EObj t (EObj t a)) (EObj t a) (EvalEndoComp m a) (FMap t hom hom (EObj t (EObj t a)) (EObj t a) (EvalEndoComp m a)))
monoidToMonadAssocAt m monAssoc =
    case fObjDict @_ @_ @t @hom @hom @a of
        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
            Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t (EObj t a)) of
                Dict -> case evalEndoSpec @a m of
                    Reveal ma Refl -> case evalEndoSpec @(EObj t a) m of
                        Reveal mTa Refl ->
                            eqSym (monadAssocLhsReduce @t @a ma mTa)
                                ~== monAssoc
                                ~== monadAssocRhsReduce @t @a ma

-- | Reverse proof: every monoid object @(t, unit, mult)@ in the monoidal
-- category @EndoCat hom@ is a categorical monad on @hom@.
monoidInEndofunctorsToMonad ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type}
           {unit :: EndoCat hom IdF t}
           {mult :: EndoCat hom (CompF t t hom) t}.
    MonoidObject (EndoCat hom) t unit mult ->
    CatMonad hom t (EndoMorNT hom IdF t unit) (EndoMorNT hom (CompF t t hom) t mult)
monoidInEndofunctorsToMonad (MkMonoidObject (Reveal u Refl) (Reveal m Refl) (MkEqMor (MkEndoCatEq monLeft)) (MkEqMor (MkEndoCatEq monRight)) (MkEqMor (MkEndoCatEq monAssoc))) =
    MkCatMonad
        (endoMorToNatTrans u)
        (endoMorToNatTrans m)
        (\ @a -> monoidToMonadLeftAt @a u m (monLeft @a))
        (\ @a -> monoidToMonadRightAt @a u m (monRight @a))
        (\ @a -> monoidToMonadAssocAt @a m (monAssoc @a))

-- | Recover the exact 'CatMonad' with tags @etaTag@ and @muTag@ from an 'EndoMonoid'.
endoMonoidToMonad ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type}.
    EndoMonoid hom t etaTag muTag ->
    CatMonad hom t etaTag muTag
endoMonoidToMonad (MkEndoMonoid (MkMonoidObject (Reveal u Refl) (Reveal m Refl) (MkEqMor (MkEndoCatEq monLeft)) (MkEqMor (MkEndoCatEq monRight)) (MkEqMor (MkEndoCatEq monAssoc))) eqU eqM) =
    MkCatMonad
        ( MkGenNatTrans
            ( \ @a -> case eqU @a of
                Refl -> evalEndoSpec @a u
            )
            ( \ @a @b k -> case eqU @a of
                Refl -> case eqU @b of
                    Refl -> endoMorNaturality u k
            )
        )
        ( MkGenNatTrans
            ( \ @a -> case eqM @a of
                Refl -> evalEndoSpec @a m
            )
            ( \ @a @b k -> case eqM @a of
                Refl -> case eqM @b of
                    Refl -> endoMorNaturality m k
            )
        )
        ( \ @a -> case fObjDict @_ @_ @t @hom @hom @a of
            Dict -> case eqU @(EObj t a) of
                Refl -> case eqM @a of
                    Refl -> monoidToMonadLeftAt @a u m (monLeft @a)
        )
        ( \ @a -> case eqU @a of
            Refl -> case eqM @a of
                Refl -> monoidToMonadRightAt @a u m (monRight @a)
        )
        ( \ @a -> case fObjDict @_ @_ @t @hom @hom @a of
            Dict -> case eqM @a of
                Refl -> case eqM @(EObj t a) of
                    Refl -> monoidToMonadAssocAt @a m (monAssoc @a)
        )

-- | Round-trip theorem 1: converting a 'CatMonad' to an 'EndoMonoid' and back
-- preserves both unit and multiplication components pointwise.
monadRoundTrip ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} (a :: obj).
    (CatObj hom a) =>
    CatMonad hom t etaTag muTag ->
    ( EqMor hom a (EObj t a) (NtComp etaTag hom hom IdF t a) (NtComp etaTag hom hom IdF t a)
    , EqMor hom (EObj t (EObj t a)) (EObj t a) (NtComp muTag hom hom (CompF t t hom) t a) (NtComp muTag hom hom (CompF t t hom) t a)
    )
monadRoundTrip m =
    case endoMonoidToMonad (monadToMonoidInEndofunctors m) of
        MkCatMonad _ _ _ _ _ -> case fObjDict @_ @_ @t @hom @hom @a of
            Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
                Dict -> (eqRefl, eqRefl)

-- | Round-trip theorem 2: converting a 'MonoidObject' in @EndoCat hom@ to a
-- 'CatMonad' and back recovers pointwise equivalent unit and multiplication
-- morphisms in @EndoCat hom@.
monoidRoundTrip ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type}
           {unit :: EndoCat hom IdF t}
           {mult :: EndoCat hom (CompF t t hom) t}
           (a :: obj).
    (CatObj hom a) =>
    MonoidObject (EndoCat hom) t unit mult ->
    ( EqMor hom a (EObj t a) (NtComp (EndoMorNT hom IdF t unit) hom hom IdF t a) (EvalEndoComp unit a)
    , EqMor hom (EObj t (EObj t a)) (EObj t a) (NtComp (EndoMorNT hom (CompF t t hom) t mult) hom hom (CompF t t hom) t a) (EvalEndoComp mult a)
    )
monoidRoundTrip mo =
    case monadToMonoidInEndofunctors (monoidInEndofunctorsToMonad mo) of
        MkEndoMonoid (MkMonoidObject _ _ _ _ _) _ _ ->
            case fObjDict @_ @_ @t @hom @hom @a of
                Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
                    Dict -> (eqRefl, eqRefl)

-- ---------------------------------------------------------------------------
-- Monads induced by adjunctions: F -| G gives a monad on G . F
-- ---------------------------------------------------------------------------

-- | Multiplication tag @mu_a = G(eps_{F a})@ for the monad induced by @F -| G@.
data AdjMonadMuTag (f :: Type) (g :: Type) (epsTag :: Type) (homD :: objD -> objD -> Type)

type instance
    forall objC objD f g epsTag (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) a.
    NtComp (AdjMonadMuTag f g epsTag homD) homC homC (CompF (CompF g f homD) (CompF g f homD) homC) (CompF g f homD) a =
        FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FObj @objC @objD f a) (NtComp epsTag homD homD (CompF f g homC) IdF (FObj @objC @objD f a))

adjMonadMuNat ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {epsTag :: Type} {a :: objC} {b :: objC}.
    (GenCat homC, GenCat homD, GenFunctor f homC homD, GenFunctor g homD homC, CatObj homC a, CatObj homC b) =>
    GenNatTrans epsTag homD homD (CompF f g homC) IdF ->
    foreach (k :: homC a b) ->
    EqMor
        homC
        (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))
        (FObj @objD @objC g (FObj @objC @objD f b))
        ( CompMor
            homC
            (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))
            (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f b))))
            (FObj @objD @objC g (FObj @objC @objD f b))
            (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f b))) (FObj @objC @objD f b) (NtComp epsTag homD homD (CompF f g homC) IdF (FObj @objC @objD f b)))
            (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f b))) (FMap f homC homD (FObj @objD @objC g (FObj @objC @objD f a)) (FObj @objD @objC g (FObj @objC @objD f b)) (FMap g homD homC (FObj @objC @objD f a) (FObj @objC @objD f b) (FMap f homC homD a b k))))
        )
        ( CompMor
            homC
            (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))
            (FObj @objD @objC g (FObj @objC @objD f a))
            (FObj @objD @objC g (FObj @objC @objD f b))
            (FMap g homD homC (FObj @objC @objD f a) (FObj @objC @objD f b) (FMap f homC homD a b k))
            (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FObj @objC @objD f a) (NtComp epsTag homD homD (CompF f g homC) IdF (FObj @objC @objD f a)))
        )
adjMonadMuNat (MkGenNatTrans epsC epsNat) k =
    case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @f @homC @homD @b of
            Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objC @objD f a) of
                Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objC @objD f b) of
                    Dict -> case fObjDict @_ @_ @f @homC @homD @(FObj @objD @objC g (FObj @objC @objD f a)) of
                        Dict -> case fObjDict @_ @_ @f @homC @homD @(FObj @objD @objC g (FObj @objC @objD f b)) of
                            Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) of
                                Dict -> case fMapSpec @_ @_ @f @homC @homD k of
                                    Reveal fk Refl -> case fMapSpec @_ @_ @g @homD @homC fk of
                                        Reveal gfk Refl -> case fMapSpec @_ @_ @f @homC @homD gfk of
                                            Reveal fgfk Refl -> case epsC @(FObj @objC @objD f b) of
                                                Reveal epFb Refl -> case epsC @(FObj @objC @objD f a) of
                                                    Reveal epFa Refl -> case compSpec @_ @homD epFb fgfk of
                                                        Reveal lhsD Refl -> case compSpec @_ @homD fk epFa of
                                                            Reveal rhsD Refl ->
                                                                eqSym (fMapComp @_ @_ @g @homD @homC epFb fgfk)
                                                                    ~== fMapCong @_ @_ @g @homD @homC lhsD rhsD (epsNat fk)
                                                                    ~== fMapComp @_ @_ @g @homD @homC fk epFa

adjMonadRightUnit ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type} (a :: objC).
    (GenCat homC, GenCat homD, GenFunctor f homC homD, GenFunctor g homD homC, CatObj homC a) =>
    Adjunction homC homD f g etaTag epsTag ->
    EqMor
        homC
        (FObj @objD @objC g (FObj @objC @objD f a))
        (FObj @objD @objC g (FObj @objC @objD f a))
        ( CompMor
            homC
            (FObj @objD @objC g (FObj @objC @objD f a))
            (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))
            (FObj @objD @objC g (FObj @objC @objD f a))
            (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FObj @objC @objD f a) (NtComp epsTag homD homD (CompF f g homC) IdF (FObj @objC @objD f a)))
            (FMap g homD homC (FObj @objC @objD f a) (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FMap f homC homD a (FObj @objD @objC g (FObj @objC @objD f a)) (NtComp etaTag homC homC IdF (CompF g f homD) a)))
        )
        (IdMor homC (FObj @objD @objC g (FObj @objC @objD f a)))
adjMonadRightUnit (MkAdjunction (MkGenNatTrans etaC _) (MkGenNatTrans epsC _) zig _) =
    case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objC @objD f a) of
            Dict -> case fObjDict @_ @_ @f @homC @homD @(FObj @objD @objC g (FObj @objC @objD f a)) of
                Dict -> case etaC @a of
                    Reveal etaA Refl -> case fMapSpec @_ @_ @f @homC @homD etaA of
                        Reveal fEtaA Refl -> case epsC @(FObj @objC @objD f a) of
                            Reveal epFa Refl -> case compSpec @_ @homD epFa fEtaA of
                                Reveal lhsD Refl -> case idSpec @_ @homD @(FObj @objC @objD f a) of
                                    Reveal idFa Refl ->
                                        eqSym (fMapComp @_ @_ @g @homD @homC epFa fEtaA)
                                            ~== fMapCong @_ @_ @g @homD @homC lhsD idFa (zig @a)
                                            ~== fMapId @_ @_ @g @homD @homC @(FObj @objC @objD f a)

adjMonadAssoc ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type} (a :: objC).
    (GenCat homC, GenCat homD, GenFunctor f homC homD, GenFunctor g homD homC, CatObj homC a) =>
    Adjunction homC homD f g etaTag epsTag ->
    EqMor
        homC
        (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))))
        (FObj @objD @objC g (FObj @objC @objD f a))
        ( CompMor
            homC
            (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))))
            (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))
            (FObj @objD @objC g (FObj @objC @objD f a))
            (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FObj @objC @objD f a) (NtComp epsTag homD homD (CompF f g homC) IdF (FObj @objC @objD f a)))
            (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))) (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (NtComp epsTag homD homD (CompF f g homC) IdF (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a)))))
        )
        ( CompMor
            homC
            (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))))
            (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))
            (FObj @objD @objC g (FObj @objC @objD f a))
            (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FObj @objC @objD f a) (NtComp epsTag homD homD (CompF f g homC) IdF (FObj @objC @objD f a)))
            (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))) (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FMap f homC homD (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a)))) (FObj @objD @objC g (FObj @objC @objD f a)) (FMap g homD homC (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) (FObj @objC @objD f a) (NtComp epsTag homD homD (CompF f g homC) IdF (FObj @objC @objD f a)))))
        )
adjMonadAssoc (MkAdjunction _ (MkGenNatTrans epsC epsNat) _ _) =
    case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objC @objD f a) of
            Dict -> case fObjDict @_ @_ @f @homC @homD @(FObj @objD @objC g (FObj @objC @objD f a)) of
                Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) of
                    Dict -> case fObjDict @_ @_ @f @homC @homD @(FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a)))) of
                        Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))))) of
                            Dict -> case epsC @(FObj @objC @objD f a) of
                                Reveal epFa Refl -> case epsC @(FObj @objC @objD f (FObj @objD @objC g (FObj @objC @objD f a))) of
                                    Reveal epFgf Refl -> case fMapSpec @_ @_ @g @homD @homC epFa of
                                        Reveal gEpFa Refl -> case fMapSpec @_ @_ @f @homC @homD gEpFa of
                                            Reveal fgEpFa Refl -> case compSpec @_ @homD epFa epFgf of
                                                Reveal lhsD Refl -> case compSpec @_ @homD epFa fgEpFa of
                                                    Reveal rhsD Refl ->
                                                        eqSym (fMapComp @_ @_ @g @homD @homC epFa epFgf)
                                                            ~== fMapCong @_ @_ @g @homD @homC lhsD rhsD (eqSym (epsNat epFa))
                                                            ~== fMapComp @_ @_ @g @homD @homC epFa fgEpFa

-- | Every adjunction @F -| G@ induces a monad on the composite endofunctor @G . F@.
adjunctionToMonad ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type}.
    Adjunction homC homD f g etaTag epsTag ->
    CatMonad homC (CompF g f homD) etaTag (AdjMonadMuTag f g epsTag homD)
adjunctionToMonad adj@(MkAdjunction eta eps@(MkGenNatTrans epsC _) _ zag) =
    MkCatMonad
        eta
        ( MkGenNatTrans
            ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objC @objD f a) of
                    Dict -> case fObjDict @_ @_ @f @homC @homD @(FObj @objD @objC g (FObj @objC @objD f a)) of
                        Dict -> case epsC @(FObj @objC @objD f a) of
                            Reveal epFa Refl -> fMapSpec @_ @_ @g @homD @homC epFa
            )
            (\ @_ @_ k -> adjMonadMuNat eps k)
        )
        ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> zag @(FObj @objC @objD f a)
        )
        (\ @a -> adjMonadRightUnit @a adj)
        (\ @a -> adjMonadAssoc @a adj)

-- ---------------------------------------------------------------------------
-- Kleisli category and Kleisli adjunction
-- ---------------------------------------------------------------------------

-- | Morphisms in the Kleisli category of a monad @(t, etaTag, muTag)@ on @hom@.
-- A Kleisli morphism from @a@ to @b@ is a morphism @hom a (EObj t b)@.
data Kleisli
    (hom :: obj -> obj -> Type)
    (t :: Type)
    (etaTag :: Type)
    (muTag :: Type)
    (a :: obj)
    (b :: obj)
    = MkKleisli (hom a (EObj t b))

-- | Project the underlying @hom a (EObj t b)@ morphism from a 'Kleisli' morphism.
type family UnKleisli (k :: Kleisli hom t etaTag muTag a b) :: hom a (EObj t b) where
    UnKleisli (MkKleisli m) = m

-- | Morphism equivalence in the Kleisli category, inherited from @hom@.
type KleisliEq ::
    forall {obj}.
    forall (hom :: obj -> obj -> Type) ->
    forall (t :: Type) ->
    forall (etaTag :: Type) ->
    forall (muTag :: Type) ->
    forall (a :: obj) ->
    forall (b :: obj) ->
    Kleisli hom t etaTag muTag a b ->
    Kleisli hom t etaTag muTag a b ->
    Type
data KleisliEq hom t etaTag muTag a b f g where
    MkKleisliEq ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}
               {f :: Kleisli hom t etaTag muTag a b}
               {g :: Kleisli hom t etaTag muTag a b}.
        EqMor hom a (EObj t b) (UnKleisli f) (UnKleisli g) ->
        KleisliEq hom t etaTag muTag a b f g

type instance CatObj (Kleisli hom t etaTag muTag) a = CatObj hom a
type instance MorEq (Kleisli hom t etaTag muTag) a b f g = KleisliEq hom t etaTag muTag a b f g
type instance IdMor (Kleisli hom t etaTag muTag) a = MkKleisli (NtComp etaTag hom hom IdF t a)
type instance
    CompMor (Kleisli hom t etaTag muTag) a b c g f =
        MkKleisli
            ( CompMor
                hom
                a
                (EObj t b)
                (EObj t c)
                ( CompMor
                    hom
                    (EObj t b)
                    (EObj t (EObj t c))
                    (EObj t c)
                    (NtComp muTag hom hom (CompF t t hom) t c)
                    (FMap t hom hom b (EObj t c) (UnKleisli g))
                )
                (UnKleisli f)
            )

kleisliCompSpec ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj} {c :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g :: Kleisli hom t etaTag muTag b c) ->
    foreach (f :: Kleisli hom t etaTag muTag a b) ->
    Inspect (CompMor (Kleisli hom t etaTag muTag) a b c g f)
kleisliCompSpec (MkKleisli g) (MkKleisli f) =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad _ (MkGenNatTrans muC _) _ _ _ ->
            case fObjDict @_ @_ @t @hom @hom @b of
                Dict -> case fObjDict @_ @_ @t @hom @hom @c of
                    Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t c) of
                        Dict -> case muC @c of
                            Reveal muC' Refl -> case fMapSpec @_ @_ @t @hom @hom g of
                                Reveal tg Refl -> case compSpec @_ @hom muC' tg of
                                    Reveal extG Refl -> case compSpec @_ @hom extG f of
                                        Reveal res Refl -> Reveal (MkKleisli res) Refl

unKleisliSpec ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
    foreach (k :: Kleisli hom t etaTag muTag a b) ->
    some (m :: hom a (EObj t b)) | k :~: MkKleisli m
unKleisliSpec (MkKleisli m) = Pair m Refl

kleisliCompCong ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj} {c :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g1 :: Kleisli hom t etaTag muTag b c) ->
    foreach (g2 :: Kleisli hom t etaTag muTag b c) ->
    foreach (f1 :: Kleisli hom t etaTag muTag a b) ->
    foreach (f2 :: Kleisli hom t etaTag muTag a b) ->
    EqMor (Kleisli hom t etaTag muTag) b c g1 g2 ->
    EqMor (Kleisli hom t etaTag muTag) a b f1 f2 ->
    EqMor (Kleisli hom t etaTag muTag) a c (CompMor (Kleisli hom t etaTag muTag) a b c g1 f1) (CompMor (Kleisli hom t etaTag muTag) a b c g2 f2)
kleisliCompCong kg1 kg2 kf1 kf2 (MkEqMor (MkKleisliEq eqG)) (MkEqMor (MkKleisliEq eqF)) =
    case unKleisliSpec kg1 of
        Pair g1 Refl -> case unKleisliSpec kg2 of
            Pair g2 Refl -> case unKleisliSpec kf1 of
                Pair f1 Refl -> case unKleisliSpec kf2 of
                    Pair f2 Refl ->
                        case catMonad @obj @hom @t @etaTag @muTag of
                            MkCatMonad _ (MkGenNatTrans muC _) _ _ _ ->
                                case fObjDict @_ @_ @t @hom @hom @b of
                                    Dict -> case fObjDict @_ @_ @t @hom @hom @c of
                                        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t c) of
                                            Dict -> case muC @c of
                                                Reveal muC' Refl -> case fMapSpec @_ @_ @t @hom @hom g1 of
                                                    Reveal tg1 Refl -> case fMapSpec @_ @_ @t @hom @hom g2 of
                                                        Reveal tg2 Refl -> case compSpec @_ @hom muC' tg1 of
                                                            Reveal ext1 Refl -> case compSpec @_ @hom muC' tg2 of
                                                                Reveal ext2 Refl ->
                                                                    MkEqMor
                                                                        ( MkKleisliEq
                                                                            ( compCong
                                                                                ext1
                                                                                ext2
                                                                                f1
                                                                                f2
                                                                                (compCongR muC' tg1 tg2 (fMapCong @_ @_ @t @hom @hom g1 g2 eqG))
                                                                                eqF
                                                                            )
                                                                        )

kleisliIdLeft ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (f :: Kleisli hom t etaTag muTag a b) ->
    EqMor (Kleisli hom t etaTag muTag) a b (CompMor (Kleisli hom t etaTag muTag) a b b (IdMor (Kleisli hom t etaTag muTag) b) f) f
kleisliIdLeft (MkKleisli f) =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC _) (MkGenNatTrans muC _) _ rightLaw _ ->
            case fObjDict @_ @_ @t @hom @hom @b of
                Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                    Dict -> case etaC @b of
                        Reveal etaB Refl -> case muC @b of
                            Reveal muB Refl -> case fMapSpec @_ @_ @t @hom @hom etaB of
                                Reveal tEtaB Refl -> case compSpec @_ @hom muB tEtaB of
                                    Reveal lhs Refl ->
                                        MkEqMor (MkKleisliEq (compCongLId lhs f (rightLaw @b)))

kleisliIdRight ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (f :: Kleisli hom t etaTag muTag a b) ->
    EqMor (Kleisli hom t etaTag muTag) a b (CompMor (Kleisli hom t etaTag muTag) a a b f (IdMor (Kleisli hom t etaTag muTag) a)) f
kleisliIdRight (MkKleisli f) =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC etaNat) (MkGenNatTrans muC _) leftLaw _ _ ->
            case fObjDict @_ @_ @t @hom @hom @a of
                Dict -> case fObjDict @_ @_ @t @hom @hom @b of
                    Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                        Dict -> case etaC @a of
                            Reveal etaA Refl -> case etaC @(EObj t b) of
                                Reveal etaTb Refl -> case muC @b of
                                    Reveal muB Refl -> case fMapSpec @_ @_ @t @hom @hom f of
                                        Reveal tf Refl -> case compSpec @_ @hom tf etaA of
                                            Reveal tfEtaA Refl -> case compSpec @_ @hom etaTb f of
                                                Reveal etaTbF Refl -> case compSpec @_ @hom muB etaTb of
                                                    Reveal muEta Refl ->
                                                        MkEqMor
                                                            ( MkKleisliEq
                                                                ( compAssocE muB tf etaA
                                                                    ~== compCongR muB tfEtaA etaTbF (eqSym (etaNat f))
                                                                    ~== eqSym (compAssocE muB etaTb f)
                                                                    ~== compCongLId muEta f (leftLaw @b)
                                                                )
                                                            )

kleisliAssocMid ::
    forall {obj} {hom :: obj -> obj -> Type} (t :: Type) (c :: obj) (d :: obj).
    ( GenCat hom
    , GenFunctor t hom hom
    , CatObj hom c
    , CatObj hom d
    , CatObj hom (EObj t c)
    , CatObj hom (EObj t d)
    , CatObj hom (EObj t (EObj t c))
    , CatObj hom (EObj t (EObj t d))
    , CatObj hom (EObj t (EObj t (EObj t d)))
    ) =>
    foreach (muCc :: hom (EObj t (EObj t c)) (EObj t c)) ->
    foreach (muCd :: hom (EObj t (EObj t d)) (EObj t d)) ->
    foreach (muCtd :: hom (EObj t (EObj t (EObj t d))) (EObj t (EObj t d))) ->
    foreach (th :: hom (EObj t c) (EObj t (EObj t d))) ->
    EqMor
        hom
        (EObj t (EObj t c))
        (EObj t (EObj t d))
        (CompMor hom (EObj t (EObj t c)) (EObj t (EObj t (EObj t d))) (EObj t (EObj t d)) muCtd (FMap t hom hom (EObj t c) (EObj t (EObj t d)) th))
        (CompMor hom (EObj t (EObj t c)) (EObj t c) (EObj t (EObj t d)) th muCc) ->
    EqMor
        hom
        (EObj t (EObj t (EObj t d)))
        (EObj t d)
        (CompMor hom (EObj t (EObj t (EObj t d))) (EObj t (EObj t d)) (EObj t d) muCd muCtd)
        (CompMor hom (EObj t (EObj t (EObj t d))) (EObj t (EObj t d)) (EObj t d) muCd (FMap t hom hom (EObj t (EObj t d)) (EObj t d) muCd)) ->
    EqMor
        hom
        (EObj t (EObj t c))
        (EObj t d)
        (CompMor hom (EObj t (EObj t c)) (EObj t (EObj t d)) (EObj t d) muCd (CompMor hom (EObj t (EObj t c)) (EObj t c) (EObj t (EObj t d)) th muCc))
        (CompMor hom (EObj t (EObj t c)) (EObj t (EObj t d)) (EObj t d) muCd (FMap t hom hom (EObj t c) (EObj t d) (CompMor hom (EObj t c) (EObj t (EObj t d)) (EObj t d) muCd th)))
kleisliAssocMid muCc muCd muCtd th natH assocD =
    case fMapSpec @_ @_ @t @hom @hom th of
        Reveal tth Refl -> case fMapSpec @_ @_ @t @hom @hom muCd of
            Reveal tMuD Refl -> case compSpec @_ @hom th muCc of
                Reveal thMuC Refl -> case compSpec @_ @hom muCtd tth of
                    Reveal muTth Refl -> case compSpec @_ @hom muCd muCtd of
                        Reveal muMu Refl -> case compSpec @_ @hom muCd tMuD of
                            Reveal muTMu Refl ->
                                compCongR muCd thMuC muTth (eqSym natH)
                                    ~== eqSym (compAssocE muCd muCtd tth)
                                    ~== compCongL muMu muTMu tth assocD
                                    ~== compAssocE muCd tMuD tth
                                    ~== eqSym (compCongRFMapComp @t muCd muCd th)

kleisliAssocCombine ::
    forall {obj} {hom :: obj -> obj -> Type} (t :: Type) (b :: obj) (c :: obj) (d :: obj).
    ( GenCat hom
    , GenFunctor t hom hom
    , CatObj hom b
    , CatObj hom c
    , CatObj hom d
    , CatObj hom (EObj t b)
    , CatObj hom (EObj t c)
    , CatObj hom (EObj t d)
    , CatObj hom (EObj t (EObj t c))
    , CatObj hom (EObj t (EObj t d))
    ) =>
    foreach (muCc :: hom (EObj t (EObj t c)) (EObj t c)) ->
    foreach (muCd :: hom (EObj t (EObj t d)) (EObj t d)) ->
    foreach (th :: hom (EObj t c) (EObj t (EObj t d))) ->
    foreach (g :: hom b (EObj t c)) ->
    EqMor
        hom
        (EObj t (EObj t c))
        (EObj t d)
        (CompMor hom (EObj t (EObj t c)) (EObj t (EObj t d)) (EObj t d) muCd (CompMor hom (EObj t (EObj t c)) (EObj t c) (EObj t (EObj t d)) th muCc))
        (CompMor hom (EObj t (EObj t c)) (EObj t (EObj t d)) (EObj t d) muCd (FMap t hom hom (EObj t c) (EObj t d) (CompMor hom (EObj t c) (EObj t (EObj t d)) (EObj t d) muCd th))) ->
    EqMor
        hom
        (EObj t b)
        (EObj t d)
        (CompMor hom (EObj t b) (EObj t c) (EObj t d) (CompMor hom (EObj t c) (EObj t (EObj t d)) (EObj t d) muCd th) (CompMor hom (EObj t b) (EObj t (EObj t c)) (EObj t c) muCc (FMap t hom hom b (EObj t c) g)))
        (CompMor hom (EObj t b) (EObj t (EObj t d)) (EObj t d) muCd (FMap t hom hom b (EObj t d) (CompMor hom b (EObj t c) (EObj t d) (CompMor hom (EObj t c) (EObj t (EObj t d)) (EObj t d) muCd th) g)))
kleisliAssocCombine muCc muCd th g midEq =
    case fMapSpec @_ @_ @t @hom @hom g of
        Reveal tg Refl -> case compSpec @_ @hom muCd th of
            Reveal extH Refl -> case compSpec @_ @hom muCc tg of
                Reveal extG Refl -> case fMapSpec @_ @_ @t @hom @hom extH of
                    Reveal tExtH Refl -> case compSpec @_ @hom th muCc of
                        Reveal thMuC Refl -> case compSpec @_ @hom muCd thMuC of
                            Reveal step1L Refl -> case compSpec @_ @hom muCd tExtH of
                                Reveal step1R Refl ->
                                    compAssocE muCd th extG
                                        ~== compCongRAssocSym muCd th muCc tg
                                        ~== eqSym (compAssocE muCd thMuC tg)
                                        ~== compCongL step1L step1R tg midEq
                                        ~== compAssocE muCd tExtH tg
                                        ~== eqSym (compCongRFMapComp @t muCd extH g)

kleisliAssocInner ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) (b :: obj) (c :: obj) (d :: obj).
    (KnownCatMonad hom t etaTag muTag, CatObj hom b, CatObj hom c, CatObj hom d, CatObj hom (EObj t b), CatObj hom (EObj t c), CatObj hom (EObj t d), CatObj hom (EObj t (EObj t c)), CatObj hom (EObj t (EObj t d)), CatObj hom (EObj t (EObj t (EObj t d)))) =>
    foreach (h :: hom c (EObj t d)) ->
    foreach (g :: hom b (EObj t c)) ->
    EqMor
        hom
        (EObj t b)
        (EObj t d)
        ( CompMor
            hom
            (EObj t b)
            (EObj t c)
            (EObj t d)
            (CompMor hom (EObj t c) (EObj t (EObj t d)) (EObj t d) (NtComp muTag hom hom (CompF t t hom) t d) (FMap t hom hom c (EObj t d) h))
            (CompMor hom (EObj t b) (EObj t (EObj t c)) (EObj t c) (NtComp muTag hom hom (CompF t t hom) t c) (FMap t hom hom b (EObj t c) g))
        )
        ( CompMor
            hom
            (EObj t b)
            (EObj t (EObj t d))
            (EObj t d)
            (NtComp muTag hom hom (CompF t t hom) t d)
            (FMap t hom hom b (EObj t d) (CompMor hom b (EObj t c) (EObj t d) (CompMor hom (EObj t c) (EObj t (EObj t d)) (EObj t d) (NtComp muTag hom hom (CompF t t hom) t d) (FMap t hom hom c (EObj t d) h)) g))
        )
kleisliAssocInner h g =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad _ (MkGenNatTrans muC muNat) _ _ assocLaw ->
            case muC @c of
                Reveal muCc Refl -> case muC @d of
                    Reveal muCd Refl -> case muC @(EObj t d) of
                        Reveal muCtd Refl -> case fMapSpec @_ @_ @t @hom @hom h of
                            Reveal th Refl ->
                                kleisliAssocCombine @t @b @c @d muCc muCd th g (kleisliAssocMid @t @c @d muCc muCd muCtd th (muNat h) (assocLaw @d))

kleisliCompAssoc ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d) =>
    foreach (h :: Kleisli hom t etaTag muTag c d) ->
    foreach (g :: Kleisli hom t etaTag muTag b c) ->
    foreach (f :: Kleisli hom t etaTag muTag a b) ->
    EqMor
        (Kleisli hom t etaTag muTag)
        a
        d
        (CompMor (Kleisli hom t etaTag muTag) a b d (CompMor (Kleisli hom t etaTag muTag) b c d h g) f)
        (CompMor (Kleisli hom t etaTag muTag) a c d h (CompMor (Kleisli hom t etaTag muTag) a b c g f))
kleisliCompAssoc kh kg kf =
    case unKleisliSpec kh of
        Pair h Refl -> case unKleisliSpec kg of
            Pair g Refl -> case unKleisliSpec kf of
                Pair f Refl ->
                    case catMonad @obj @hom @t @etaTag @muTag of
                        MkCatMonad _ (MkGenNatTrans muC _) _ _ _ ->
                            case fObjDict @_ @_ @t @hom @hom @b of
                                Dict -> case fObjDict @_ @_ @t @hom @hom @c of
                                    Dict -> case fObjDict @_ @_ @t @hom @hom @d of
                                        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t c) of
                                            Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t d) of
                                                Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t (EObj t d)) of
                                                    Dict -> case muC @c of
                                                        Reveal muCc Refl -> case muC @d of
                                                            Reveal muCd Refl -> case fMapSpec @_ @_ @t @hom @hom h of
                                                                Reveal th Refl -> case fMapSpec @_ @_ @t @hom @hom g of
                                                                    Reveal tg Refl -> case compSpec @_ @hom muCd th of
                                                                        Reveal extH Refl -> case compSpec @_ @hom muCc tg of
                                                                            Reveal extG Refl -> case compSpec @_ @hom extH extG of
                                                                                Reveal lhsMid Refl -> case compSpec @_ @hom extH g of
                                                                                    Reveal hg Refl -> case fMapSpec @_ @_ @t @hom @hom hg of
                                                                                        Reveal thg Refl -> case compSpec @_ @hom muCd thg of
                                                                                            Reveal rhsMid Refl ->
                                                                                                MkEqMor
                                                                                                    ( MkKleisliEq
                                                                                                        ( eqSym
                                                                                                            ( eqSym (compAssocE extH extG f)
                                                                                                                ~== compCongL lhsMid rhsMid f (kleisliAssocInner @hom @t @etaTag @muTag @b @c @d h g)
                                                                                                            )
                                                                                                        )
                                                                                                    )

kleisliEqRefl ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {a :: obj} {b :: obj} {f :: Kleisli hom t etaTag muTag a b}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    EqMor (Kleisli hom t etaTag muTag) a b f f
kleisliEqRefl =
    case fObjDict @_ @_ @t @hom @hom @b of
        Dict -> MkEqMor (MkKleisliEq eqRefl)

kleisliEqSym ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {a :: obj} {b :: obj}
           {f :: Kleisli hom t etaTag muTag a b} {g :: Kleisli hom t etaTag muTag a b}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    EqMor (Kleisli hom t etaTag muTag) a b f g ->
    EqMor (Kleisli hom t etaTag muTag) a b g f
kleisliEqSym (MkEqMor (MkKleisliEq e)) =
    case fObjDict @_ @_ @t @hom @hom @b of
        Dict -> MkEqMor (MkKleisliEq (eqSym e))

kleisliEqTrans ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {a :: obj} {b :: obj}
           {f :: Kleisli hom t etaTag muTag a b} {g :: Kleisli hom t etaTag muTag a b} {h :: Kleisli hom t etaTag muTag a b}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    EqMor (Kleisli hom t etaTag muTag) a b f g ->
    EqMor (Kleisli hom t etaTag muTag) a b g h ->
    EqMor (Kleisli hom t etaTag muTag) a b f h
kleisliEqTrans (MkEqMor (MkKleisliEq e1)) (MkEqMor (MkKleisliEq e2)) =
    case fObjDict @_ @_ @t @hom @hom @b of
        Dict -> MkEqMor (MkKleisliEq (eqTrans e1 e2))

instance (KnownCatMonad hom t etaTag muTag) => GenCat (Kleisli hom t etaTag muTag) where
    idSpec @a =
        case catMonad @_ @hom @t @etaTag @muTag of
            MkCatMonad (MkGenNatTrans etaC _) _ _ _ _ -> case etaC @a of
                Reveal etaA Refl -> Reveal (MkKleisli etaA) Refl
    compSpec = kleisliCompSpec
    eqRefl = kleisliEqRefl @hom @t @etaTag @muTag
    eqSym = kleisliEqSym @hom @t @etaTag @muTag
    eqTrans = kleisliEqTrans @hom @t @etaTag @muTag
    compCong = kleisliCompCong
    idLeftE = kleisliIdLeft
    idRightE = kleisliIdRight
    compAssocE = kleisliCompAssoc

-- | Free Kleisli functor @F_K : C -> Kleisli(T)@.
data KleisliFreeF (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type)

type instance FObj (KleisliFreeF hom t etaTag muTag) a = a
type instance
    FMap (KleisliFreeF hom t etaTag muTag) hom (Kleisli hom t etaTag muTag) a b m =
        MkKleisli (CompMor hom a b (EObj t b) (NtComp etaTag hom hom IdF t b) m)
type instance FunctorExtra (KleisliFreeF hom t etaTag muTag) hom (Kleisli hom t etaTag muTag) = KnownCatMonad hom t etaTag muTag

kleisliFreeMapSpec ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (m :: hom a b) ->
    Inspect (MkKleisli (CompMor hom a b (EObj t b) (NtComp etaTag hom hom IdF t b) m) :: Kleisli hom t etaTag muTag a b)
kleisliFreeMapSpec m =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC _) _ _ _ _ -> case fObjDict @_ @_ @t @hom @hom @b of
            Dict -> case etaC @b of
                Reveal etaB Refl -> case compSpec @_ @hom etaB m of
                    Reveal r Refl -> Reveal (MkKleisli r) Refl

kleisliFreeMapCong ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (m1 :: hom a b) ->
    foreach (m2 :: hom a b) ->
    EqMor hom a b m1 m2 ->
    EqMor
        (Kleisli hom t etaTag muTag)
        a
        b
        (MkKleisli (CompMor hom a b (EObj t b) (NtComp etaTag hom hom IdF t b) m1))
        (MkKleisli (CompMor hom a b (EObj t b) (NtComp etaTag hom hom IdF t b) m2))
kleisliFreeMapCong m1 m2 eqM =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC _) _ _ _ _ -> case fObjDict @_ @_ @t @hom @hom @b of
            Dict -> case etaC @b of
                Reveal etaB Refl -> MkEqMor (MkKleisliEq (compCongR etaB m1 m2 eqM))

kleisliFreeMapComp ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj} {c :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    EqMor
        (Kleisli hom t etaTag muTag)
        a
        c
        (MkKleisli (CompMor hom a c (EObj t c) (NtComp etaTag hom hom IdF t c) (CompMor hom a b c g f)))
        ( CompMor
            (Kleisli hom t etaTag muTag)
            a
            b
            c
            (MkKleisli (CompMor hom b c (EObj t c) (NtComp etaTag hom hom IdF t c) g))
            (MkKleisli (CompMor hom a b (EObj t b) (NtComp etaTag hom hom IdF t b) f))
        )
kleisliFreeMapComp g f =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC etaNat) (MkGenNatTrans muC _) leftLaw _ _ ->
            case fObjDict @_ @_ @t @hom @hom @b of
                Dict -> case fObjDict @_ @_ @t @hom @hom @c of
                    Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t c) of
                        Dict -> case etaC @b of
                            Reveal etaB Refl -> case etaC @c of
                                Reveal etaC' Refl -> case etaC @(EObj t c) of
                                    Reveal etaTc Refl -> case muC @c of
                                        Reveal muC' Refl -> case compSpec @_ @hom etaC' g of
                                            Reveal etaCg Refl -> case compSpec @_ @hom etaB f of
                                                Reveal etaBf Refl -> case fMapSpec @_ @_ @t @hom @hom etaCg of
                                                    Reveal tEtaCg Refl -> case compSpec @_ @hom muC' tEtaCg of
                                                        Reveal extG Refl ->
                                                            MkEqMor
                                                                ( MkKleisliEq
                                                                    ( kleisliFreeMapCompStep @hom @t @etaTag @muTag etaB etaC' etaTc muC' g f etaCg etaBf tEtaCg extG (etaNat etaCg) (leftLaw @c) Refl Refl Refl Refl Refl Refl Refl Refl
                                                                    )
                                                                )

kleisliFreeMapCompStep ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {a :: obj} {b :: obj} {c :: obj}.
    (GenCat hom, GenFunctor t hom hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom (EObj t b), CatObj hom (EObj t c), CatObj hom (EObj t (EObj t c))) =>
    foreach (etaB :: hom b (EObj t b)) ->
    foreach (etaC' :: hom c (EObj t c)) ->
    foreach (etaTc :: hom (EObj t c) (EObj t (EObj t c))) ->
    foreach (muC' :: hom (EObj t (EObj t c)) (EObj t c)) ->
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    foreach (etaCg :: hom b (EObj t c)) ->
    foreach (etaBf :: hom a (EObj t b)) ->
    foreach (tEtaCg :: hom (EObj t b) (EObj t (EObj t c))) ->
    foreach (extG :: hom (EObj t b) (EObj t c)) ->
    EqMor hom b (EObj t (EObj t c)) (CompMor hom b (EObj t c) (EObj t (EObj t c)) etaTc etaCg) (CompMor hom b (EObj t b) (EObj t (EObj t c)) tEtaCg etaB) ->
    EqMor hom (EObj t c) (EObj t c) (CompMor hom (EObj t c) (EObj t (EObj t c)) (EObj t c) muC' etaTc) (IdMor hom (EObj t c)) ->
    etaB :~: NtComp etaTag hom hom IdF t b ->
    etaC' :~: NtComp etaTag hom hom IdF t c ->
    etaTc :~: NtComp etaTag hom hom IdF t (EObj t c) ->
    muC' :~: NtComp muTag hom hom (CompF t t hom) t c ->
    etaCg :~: CompMor hom b c (EObj t c) etaC' g ->
    etaBf :~: CompMor hom a b (EObj t b) etaB f ->
    tEtaCg :~: FMap t hom hom b (EObj t c) etaCg ->
    extG :~: CompMor hom (EObj t b) (EObj t (EObj t c)) (EObj t c) muC' tEtaCg ->
    EqMor
        hom
        a
        (EObj t c)
        (CompMor hom a c (EObj t c) etaC' (CompMor hom a b c g f))
        (CompMor hom a (EObj t b) (EObj t c) extG etaBf)
kleisliFreeMapCompStep etaB etaC' etaTc muC' g f etaCg _ tEtaCg extG natEtaCg leftC Refl Refl Refl Refl Refl Refl Refl Refl =
    case compSpec @_ @hom muC' etaTc of
        Reveal muEta Refl -> case compSpec @_ @hom etaTc etaCg of
            Reveal rhs1 Refl -> case compSpec @_ @hom tEtaCg etaB of
                Reveal rhs2 Refl -> case compSpec @_ @hom extG etaB of
                    Reveal extEta Refl ->
                        eqSym (compAssocE etaC' g f)
                            ~== compCongL
                                etaCg
                                extEta
                                f
                                ( eqSym (compCongLId muEta etaCg leftC)
                                    ~== compAssocE muC' etaTc etaCg
                                    ~== compCongR muC' rhs1 rhs2 natEtaCg
                                    ~== eqSym (compAssocE muC' tEtaCg etaB)
                                )
                            ~== compAssocE extG etaB f

instance (KnownCatMonad hom t etaTag muTag) => GenFunctor (KleisliFreeF hom t etaTag muTag) hom (Kleisli hom t etaTag muTag) where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec = kleisliFreeMapSpec
    fMapCong = kleisliFreeMapCong
    fMapId @a =
        case catMonad @_ @hom @t @etaTag @muTag of
            MkCatMonad (MkGenNatTrans etaC _) _ _ _ _ -> case fObjDict @_ @_ @t @hom @hom @a of
                Dict -> case etaC @a of
                    Reveal etaA Refl -> MkEqMor (MkKleisliEq (idRightE etaA))
    fMapComp = kleisliFreeMapComp

-- | Forgetful Kleisli functor @U_K : Kleisli(T) -> C@.
data KleisliForgetF (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type)

type instance FObj (KleisliForgetF hom t etaTag muTag) a = EObj t a
type instance
    FMap (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom a b k =
        CompMor
            hom
            (EObj t a)
            (EObj t (EObj t b))
            (EObj t b)
            (NtComp muTag hom hom (CompF t t hom) t b)
            (FMap t hom hom a (EObj t b) (UnKleisli k))
type instance FunctorExtra (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom = KnownCatMonad hom t etaTag muTag

kleisliForgetMapSpec ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (k :: Kleisli hom t etaTag muTag a b) ->
    Inspect (FMap (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom a b k)
kleisliForgetMapSpec (MkKleisli m) =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad _ (MkGenNatTrans muC _) _ _ _ -> case fObjDict @_ @_ @t @hom @hom @a of
            Dict -> case fObjDict @_ @_ @t @hom @hom @b of
                Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                    Dict -> case muC @b of
                        Reveal muB Refl -> case fMapSpec @_ @_ @t @hom @hom m of
                            Reveal tm Refl -> compSpec @_ @hom muB tm

kleisliForgetMapCong ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (k1 :: Kleisli hom t etaTag muTag a b) ->
    foreach (k2 :: Kleisli hom t etaTag muTag a b) ->
    EqMor (Kleisli hom t etaTag muTag) a b k1 k2 ->
    EqMor
        hom
        (EObj t a)
        (EObj t b)
        (FMap (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom a b k1)
        (FMap (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom a b k2)
kleisliForgetMapCong km1 km2 (MkEqMor (MkKleisliEq eqM)) =
    case unKleisliSpec km1 of
        Pair m1 Refl -> case unKleisliSpec km2 of
            Pair m2 Refl ->
                case catMonad @obj @hom @t @etaTag @muTag of
                    MkCatMonad _ (MkGenNatTrans muC _) _ _ _ -> case fObjDict @_ @_ @t @hom @hom @a of
                        Dict -> case fObjDict @_ @_ @t @hom @hom @b of
                            Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                                Dict -> case muC @b of
                                    Reveal muB Refl -> case fMapSpec @_ @_ @t @hom @hom m1 of
                                        Reveal tm1 Refl -> case fMapSpec @_ @_ @t @hom @hom m2 of
                                            Reveal tm2 Refl ->
                                                compCongR muB tm1 tm2 (fMapCong @_ @_ @t @hom @hom m1 m2 eqM)

kleisliForgetMapComp ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj} {c :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g :: Kleisli hom t etaTag muTag b c) ->
    foreach (f :: Kleisli hom t etaTag muTag a b) ->
    EqMor
        hom
        (EObj t a)
        (EObj t c)
        (FMap (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom a c (CompMor (Kleisli hom t etaTag muTag) a b c g f))
        ( CompMor
            hom
            (EObj t a)
            (EObj t b)
            (EObj t c)
            (FMap (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom b c g)
            (FMap (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom a b f)
        )
kleisliForgetMapComp kg kf =
    case unKleisliSpec kg of
        Pair g Refl -> case unKleisliSpec kf of
            Pair f Refl ->
                case fObjDict @_ @_ @t @hom @hom @a of
                    Dict -> case fObjDict @_ @_ @t @hom @hom @b of
                        Dict -> case fObjDict @_ @_ @t @hom @hom @c of
                            Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                                Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t c) of
                                    Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t (EObj t c)) of
                                        Dict -> eqSym (kleisliAssocInner @hom @t @etaTag @muTag @a @b @c g f)

instance (KnownCatMonad hom t etaTag muTag) => GenFunctor (KleisliForgetF hom t etaTag muTag) (Kleisli hom t etaTag muTag) hom where
    fExtraDict = Dict
    fObjDict @a = fObjDict @_ @_ @t @hom @hom @a
    fMapSpec = kleisliForgetMapSpec
    fMapCong = kleisliForgetMapCong
    fMapId @a =
        case catMonad @_ @hom @t @etaTag @muTag of
            MkCatMonad _ _ _ rightLaw _ -> rightLaw @a
    fMapComp = kleisliForgetMapComp

-- | Unit natural transformation tag for the Kleisli adjunction.
data KleisliUnitNT (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type)

type instance
    NtComp
        (KleisliUnitNT hom t etaTag muTag)
        hom
        hom
        IdF
        (CompF (KleisliForgetF hom t etaTag muTag) (KleisliFreeF hom t etaTag muTag) (Kleisli hom t etaTag muTag))
        a =
        NtComp etaTag hom hom IdF t a

-- | Counit natural transformation tag for the Kleisli adjunction.
data KleisliCounitNT (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type)

type instance
    NtComp
        (KleisliCounitNT hom t etaTag muTag)
        (Kleisli hom t etaTag muTag)
        (Kleisli hom t etaTag muTag)
        (CompF (KleisliFreeF hom t etaTag muTag) (KleisliForgetF hom t etaTag muTag) hom)
        IdF
        b =
        MkKleisli (IdMor hom (EObj t b))

kleisliCounitNat ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (k :: Kleisli hom t etaTag muTag a b) ->
    EqMor
        (Kleisli hom t etaTag muTag)
        (EObj t a)
        b
        ( CompMor
            (Kleisli hom t etaTag muTag)
            (EObj t a)
            (EObj t b)
            b
            (MkKleisli (IdMor hom (EObj t b)))
            (MkKleisli (CompMor hom (EObj t a) (EObj t b) (EObj t (EObj t b)) (NtComp etaTag hom hom IdF t (EObj t b)) (CompMor hom (EObj t a) (EObj t (EObj t b)) (EObj t b) (NtComp muTag hom hom (CompF t t hom) t b) (FMap t hom hom a (EObj t b) (UnKleisli k)))))
        )
        ( CompMor
            (Kleisli hom t etaTag muTag)
            (EObj t a)
            a
            b
            k
            (MkKleisli (IdMor hom (EObj t a)))
        )
kleisliCounitNat (MkKleisli m) =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC _) (MkGenNatTrans muC _) _ _ _ ->
            case fObjDict @_ @_ @t @hom @hom @a of
                Dict -> case fObjDict @_ @_ @t @hom @hom @b of
                    Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                        Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t (EObj t b)) of
                            Dict -> case idSpec @_ @hom @(EObj t b) of
                                Reveal idTb Refl -> case etaC @(EObj t b) of
                                    Reveal etaTb Refl -> case muC @b of
                                        Reveal muB Refl -> case fMapSpec @_ @_ @t @hom @hom m of
                                            Reveal tm Refl -> case fMapSpec @_ @_ @t @hom @hom idTb of
                                                Reveal tIdTb Refl -> case compSpec @_ @hom muB tm of
                                                    Reveal extM Refl -> case compSpec @_ @hom muB tIdTb of
                                                        Reveal muTId Refl -> case compSpec @_ @hom muTId etaTb of
                                                            Reveal muTIdEta Refl ->
                                                                MkEqMor
                                                                    ( MkKleisliEq
                                                                        ( eqSym (compAssocE muTId etaTb extM)
                                                                            ~== compCongLId muTIdEta extM (kleisliZag @hom @t @etaTag @muTag @b)
                                                                            ~== eqSym (idRightE extM)
                                                                        )
                                                                    )

kleisliZig ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) (a :: obj).
    (KnownCatMonad hom t etaTag muTag, CatObj hom a) =>
    EqMor
        (Kleisli hom t etaTag muTag)
        a
        a
        ( CompMor
            (Kleisli hom t etaTag muTag)
            a
            (EObj t a)
            a
            (MkKleisli (IdMor hom (EObj t a)))
            (MkKleisli (CompMor hom a (EObj t a) (EObj t (EObj t a)) (NtComp etaTag hom hom IdF t (EObj t a)) (NtComp etaTag hom hom IdF t a)))
        )
        (MkKleisli (NtComp etaTag hom hom IdF t a))
kleisliZig =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC _) (MkGenNatTrans muC _) _ _ _ ->
            case fObjDict @_ @_ @t @hom @hom @a of
                Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
                    Dict -> case idSpec @_ @hom @(EObj t a) of
                        Reveal idTa Refl -> case etaC @a of
                            Reveal etaA Refl -> case etaC @(EObj t a) of
                                Reveal etaTa Refl -> case muC @a of
                                    Reveal muA Refl -> case fMapSpec @_ @_ @t @hom @hom idTa of
                                        Reveal tIdTa Refl -> case compSpec @_ @hom muA tIdTa of
                                            Reveal muTId Refl -> case compSpec @_ @hom muTId etaTa of
                                                Reveal muTIdEta Refl ->
                                                    MkEqMor
                                                        ( MkKleisliEq
                                                            ( eqSym (compAssocE muTId etaTa etaA)
                                                                ~== compCongLId muTIdEta etaA (kleisliZag @hom @t @etaTag @muTag @a)
                                                            )
                                                        )

kleisliZag ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) (b :: obj).
    (KnownCatMonad hom t etaTag muTag, CatObj hom b) =>
    EqMor
        hom
        (EObj t b)
        (EObj t b)
        ( CompMor
            hom
            (EObj t b)
            (EObj t (EObj t b))
            (EObj t b)
            (CompMor hom (EObj t (EObj t b)) (EObj t (EObj t b)) (EObj t b) (NtComp muTag hom hom (CompF t t hom) t b) (FMap t hom hom (EObj t b) (EObj t b) (IdMor hom (EObj t b))))
            (NtComp etaTag hom hom IdF t (EObj t b))
        )
        (IdMor hom (EObj t b))
kleisliZag =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC _) (MkGenNatTrans muC _) leftLaw _ _ ->
            case fObjDict @_ @_ @t @hom @hom @b of
                Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                    Dict -> case idSpec @_ @hom @(EObj t b) of
                        Reveal idTb Refl -> case etaC @(EObj t b) of
                            Reveal etaTb Refl -> case muC @b of
                                Reveal muB Refl -> case fMapSpec @_ @_ @t @hom @hom idTb of
                                    Reveal tIdTb Refl -> case compSpec @_ @hom muB tIdTb of
                                        Reveal muTId Refl ->
                                            compCongL
                                                muTId
                                                muB
                                                etaTb
                                                (compCongRId muB tIdTb (fMapId @_ @_ @t @hom @hom @(EObj t b)))
                                                ~== leftLaw @b

-- | Kleisli adjunction @F_K -| U_K@ splitting any monad @(t, etaTag, muTag)@.
kleisliAdjunction ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type).
    (KnownCatMonad hom t etaTag muTag) =>
    Adjunction
        hom
        (Kleisli hom t etaTag muTag)
        (KleisliFreeF hom t etaTag muTag)
        (KleisliForgetF hom t etaTag muTag)
        (KleisliUnitNT hom t etaTag muTag)
        (KleisliCounitNT hom t etaTag muTag)
kleisliAdjunction =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC etaNat) _ _ _ _ ->
            MkAdjunction
                ( MkGenNatTrans
                    etaC
                    ( \ @_ @_ m -> kleisliUnitNat @hom @t @etaTag @muTag m etaNat
                    )
                )
                ( MkGenNatTrans
                    ( \ @b -> case fObjDict @_ @_ @t @hom @hom @b of
                        Dict -> case idSpec @_ @hom @(EObj t b) of
                            Reveal idTb Refl -> Reveal (MkKleisli idTb) Refl
                    )
                    (\ @_ @_ k -> kleisliCounitNat k)
                )
                (\ @a -> kleisliZig @hom @t @etaTag @muTag @a)
                (\ @b -> kleisliZag @hom @t @etaTag @muTag @b)

kleisliUnitNatInner ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (m :: hom a b) ->
    EqMor
        hom
        (EObj t a)
        (EObj t b)
        (CompMor hom (EObj t a) (EObj t (EObj t b)) (EObj t b) (NtComp muTag hom hom (CompF t t hom) t b) (FMap t hom hom a (EObj t b) (CompMor hom a b (EObj t b) (NtComp etaTag hom hom IdF t b) m)))
        (FMap t hom hom a b m)
kleisliUnitNatInner m =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC _) (MkGenNatTrans muC _) _ rightLaw _ ->
            case fObjDict @_ @_ @t @hom @hom @a of
                Dict -> case fObjDict @_ @_ @t @hom @hom @b of
                    Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                        Dict -> case etaC @b of
                            Reveal etaB Refl -> case muC @b of
                                Reveal muB Refl -> case fMapSpec @_ @_ @t @hom @hom m of
                                    Reveal tm Refl -> case fMapSpec @_ @_ @t @hom @hom etaB of
                                        Reveal tEtaB Refl -> case compSpec @_ @hom etaB m of
                                            Reveal etaBm Refl -> case fMapSpec @_ @_ @t @hom @hom etaBm of
                                                Reveal tEtaBm Refl -> case compSpec @_ @hom muB tEtaB of
                                                    Reveal muTEtaB Refl -> case compSpec @_ @hom tEtaB tm of
                                                        Reveal tEtaTm Refl ->
                                                            compCongR muB tEtaBm tEtaTm (fMapComp @_ @_ @t @hom @hom etaB m)
                                                                ~== eqSym (compAssocE muB tEtaB tm)
                                                                ~== compCongLId muTEtaB tm (rightLaw @b)

kleisliUnitNat ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {a :: obj} {b :: obj}.
    (KnownCatMonad hom t etaTag muTag, CatObj hom a, CatObj hom b) =>
    foreach (m :: hom a b) ->
    ( forall {x :: obj} {y :: obj}.
      (CatObj hom x, CatObj hom y) =>
      foreach (k :: hom x y) ->
      EqMor hom x (EObj t y) (CompMor hom x y (EObj t y) (NtComp etaTag hom hom IdF t y) k) (CompMor hom x (EObj t x) (EObj t y) (FMap t hom hom x y k) (NtComp etaTag hom hom IdF t x))
    ) ->
    EqMor
        hom
        a
        (EObj t b)
        (CompMor hom a b (EObj t b) (NtComp etaTag hom hom IdF t b) m)
        ( CompMor
            hom
            a
            (EObj t a)
            (EObj t b)
            (CompMor hom (EObj t a) (EObj t (EObj t b)) (EObj t b) (NtComp muTag hom hom (CompF t t hom) t b) (FMap t hom hom a (EObj t b) (CompMor hom a b (EObj t b) (NtComp etaTag hom hom IdF t b) m)))
            (NtComp etaTag hom hom IdF t a)
        )
kleisliUnitNat m etaNat =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC _) (MkGenNatTrans muC _) _ _ _ ->
            case fObjDict @_ @_ @t @hom @hom @a of
                Dict -> case fObjDict @_ @_ @t @hom @hom @b of
                    Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t b) of
                        Dict -> case etaC @a of
                            Reveal etaA Refl -> case etaC @b of
                                Reveal etaB Refl -> case muC @b of
                                    Reveal muB Refl -> case fMapSpec @_ @_ @t @hom @hom m of
                                        Reveal tm Refl -> case compSpec @_ @hom etaB m of
                                            Reveal etaBm Refl -> case fMapSpec @_ @_ @t @hom @hom etaBm of
                                                Reveal tEtaBm Refl -> case compSpec @_ @hom muB tEtaBm of
                                                    Reveal rhsFst Refl ->
                                                        etaNat m ~== eqSym (compCongL rhsFst tm etaA (kleisliUnitNatInner @hom @t @etaTag @muTag m))

-- ---------------------------------------------------------------------------
-- Eilenberg-Moore category of algebras and Eilenberg-Moore adjunction
-- ---------------------------------------------------------------------------

-- | Heterogeneous propositional equality used to keep promoted morphism indices type-family-free.
type HEq :: forall {k1} {k2}. k1 -> k2 -> Type
data HEq x y where
    HRefl :: forall {k} {x :: k}. HEq x x

-- | Carrier object in @hom@ of an Eilenberg-Moore algebra tag @alg@.
type family EMCarrier (alg :: Type) :: obj

-- | Algebra structure map @h : T (EMCarrier alg) -> EMCarrier alg@ of an Eilenberg-Moore algebra tag @alg@.
type family EMStruct (hom :: obj -> obj -> Type) (t :: Type) (alg :: Type) :: hom (EObj t (EMCarrier alg)) (EMCarrier alg)

-- | Extra constraints recoverable from an 'IsEMAlgebra' instance (such as 'CatObj' for free algebras).
type family EMExtra (hom :: obj -> obj -> Type) (t :: Type) (alg :: Type) :: Constraint

-- | An Eilenberg-Moore algebra @(EMCarrier alg, EMStruct hom t alg)@ for a monad
-- @(t, etaTag, muTag)@ on @hom@.
class
    (KnownCatMonad hom t etaTag muTag) =>
    IsEMAlgebra (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) (alg :: Type)
    where
    -- | Recover the algebra's extra constraint dictionary.
    emExtraDict :: Dict (EMExtra hom t alg)

    -- | Well-formedness of the carrier object.
    emCarrierObj :: Dict (CatObj hom (EMCarrier alg))

    -- | Runtime witness for the structure map @EMStruct hom t alg@.
    emStructSpec :: Inspect (EMStruct hom t alg)

    -- | Algebra unit law: @h . eta_a == id_a@.
    emUnitLaw ::
        EqMor
            hom
            (EMCarrier alg)
            (EMCarrier alg)
            (CompMor hom (EMCarrier alg) (EObj t (EMCarrier alg)) (EMCarrier alg) (EMStruct hom t alg) (NtComp etaTag hom hom IdF t (EMCarrier alg)))
            (IdMor hom (EMCarrier alg))

    -- | Algebra associativity law: @h . T h == h . mu_a@.
    emAssocLaw ::
        EqMor
            hom
            (EObj t (EObj t (EMCarrier alg)))
            (EMCarrier alg)
            (CompMor hom (EObj t (EObj t (EMCarrier alg))) (EObj t (EMCarrier alg)) (EMCarrier alg) (EMStruct hom t alg) (FMap t hom hom (EObj t (EMCarrier alg)) (EMCarrier alg) (EMStruct hom t alg)))
            (CompMor hom (EObj t (EObj t (EMCarrier alg))) (EObj t (EMCarrier alg)) (EMCarrier alg) (EMStruct hom t alg) (NtComp muTag hom hom (CompF t t hom) t (EMCarrier alg)))

-- | Free Eilenberg-Moore algebra @(T a, mu_a)@ on an object @a :: obj@.
data FreeEMAlg (hom :: obj -> obj -> Type) (t :: Type) (muTag :: Type) (a :: obj)

type instance EMCarrier (FreeEMAlg hom t muTag a) = EObj t a
type instance EMStruct hom t (FreeEMAlg hom t muTag a) = NtComp muTag hom hom (CompF t t hom) t a
type instance EMExtra hom t (FreeEMAlg hom t muTag a) = CatObj hom a

instance
    (KnownCatMonad hom t etaTag muTag, CatObj hom a) =>
    IsEMAlgebra hom t etaTag muTag (FreeEMAlg hom t muTag a)
    where
    emExtraDict = Dict
    emCarrierObj = fObjDict @_ @_ @t @hom @hom @a
    emStructSpec =
        case catMonad @_ @hom @t @etaTag @muTag of
            MkCatMonad _ (MkGenNatTrans muC _) _ _ _ -> muC @a
    emUnitLaw =
        case catMonad @_ @hom @t @etaTag @muTag of
            MkCatMonad _ _ leftLaw _ _ -> leftLaw @a
    emAssocLaw =
        case catMonad @_ @hom @t @etaTag @muTag of
            MkCatMonad _ _ _ _ assocLaw -> case fObjDict @_ @_ @t @hom @hom @a of
                Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t a) of
                    Dict -> case fObjDict @_ @_ @t @hom @hom @(EObj t (EObj t a)) of
                        Dict -> eqSym (assocLaw @a)

-- | Morphisms in the Eilenberg-Moore category of algebras for @(t, etaTag, muTag)@.
data EMCat
    (hom :: obj -> obj -> Type)
    (t :: Type)
    (etaTag :: Type)
    (muTag :: Type)
    (alg1 :: Type)
    (alg2 :: Type)
    where
    EMId ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} (alg :: Type).
        EMCat hom t etaTag muTag alg alg
    EMComp ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type} {alg3 :: Type}.
        EMCat hom t etaTag muTag alg2 alg3 ->
        EMCat hom t etaTag muTag alg1 alg2 ->
        EMCat hom t etaTag muTag alg1 alg3
    EMFreeMap ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {a :: obj} {b :: obj}.
        hom a b ->
        EMCat hom t etaTag muTag (FreeEMAlg hom t muTag a) (FreeEMAlg hom t muTag b)
    EMCounit ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} (alg :: Type) (a :: obj)
               (m :: hom (EObj t a) (EMCarrier alg)).
        (a :~: EMCarrier alg) ->
        HEq m (EMStruct hom t alg) ->
        EMCat hom t etaTag muTag (FreeEMAlg hom t muTag a) alg
    EMBase ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type}
               (m :: hom (EMCarrier alg1) (EMCarrier alg2)).
        Dict (IsEMAlgebra hom t etaTag muTag alg1) ->
        Dict (IsEMAlgebra hom t etaTag muTag alg2) ->
        Inspect m ->
        EqMor
            hom
            (EObj t (EMCarrier alg1))
            (EMCarrier alg2)
            (CompMor hom (EObj t (EMCarrier alg1)) (EObj t (EMCarrier alg2)) (EMCarrier alg2) (EMStruct hom t alg2) (FMap t hom hom (EMCarrier alg1) (EMCarrier alg2) m))
            (CompMor hom (EObj t (EMCarrier alg1)) (EMCarrier alg1) (EMCarrier alg2) m (EMStruct hom t alg1)) ->
        EMCat hom t etaTag muTag alg1 alg2

-- | Extract the underlying @hom@ morphism of an Eilenberg-Moore algebra homomorphism.
type EvalEM ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type}.
    EMCat hom t etaTag muTag alg1 alg2 ->
    hom (EMCarrier alg1) (EMCarrier alg2)
type family EvalEM f where
    EvalEM (EMId @alg :: EMCat hom t etaTag muTag alg alg) = IdMor hom (EMCarrier alg)
    EvalEM (EMComp (g :: EMCat hom t etaTag muTag alg2 alg3) (f :: EMCat hom t etaTag muTag alg1 alg2)) =
        CompMor hom (EMCarrier alg1) (EMCarrier alg2) (EMCarrier alg3) (EvalEM g) (EvalEM f)
    EvalEM (EMFreeMap (m :: hom a b) :: EMCat hom t etaTag muTag (FreeEMAlg hom t muTag a) (FreeEMAlg hom t muTag b)) =
        FMap t hom hom a b m
    EvalEM (EMCounit @alg @a @m _ _ :: EMCat hom t etaTag muTag (FreeEMAlg hom t muTag a) alg) = m
    EvalEM (EMBase @m _ _ _ _ :: EMCat hom t etaTag muTag alg1 alg2) = m

-- | Propagate 'IsEMAlgebra' backward from codomain to domain along any 'EMCat' morphism.
emDomObj ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag) =>
    Dict (IsEMAlgebra hom t etaTag muTag alg2) ->
    EMCat hom t etaTag muTag alg1 alg2 ->
    Dict (IsEMAlgebra hom t etaTag muTag alg1)
emDomObj d EMId = d
emDomObj d (EMComp g f) = emDomObj (emDomObj d g) f
emDomObj Dict (EMFreeMap (m :: hom a b)) =
    case emExtraDict @obj @hom @t @etaTag @muTag @(FreeEMAlg hom t muTag b) of
        Dict -> case domObj m of
            Dict -> Dict
emDomObj Dict (EMCounit @alg eqA eqM) =
    case eqA of
        Refl -> case eqM of
            HRefl -> case emCarrierObj @obj @hom @t @etaTag @muTag @alg of
                Dict -> Dict
emDomObj _ (EMBase d1 _ _ _) = d1

evalEMSpecWith ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag) =>
    Dict (IsEMAlgebra hom t etaTag muTag alg2) ->
    foreach (f :: EMCat hom t etaTag muTag alg1 alg2) ->
    Inspect (EvalEM f)
evalEMSpecWith Dict EMId =
    case emCarrierObj @obj @hom @t @etaTag @muTag @alg2 of
        Dict -> idSpec @_ @hom @(EMCarrier alg2)
evalEMSpecWith d3@Dict (EMComp (g :: EMCat hom t etaTag muTag mid alg2) f) =
    case emDomObj d3 g of
        d2@Dict -> case emDomObj d2 f of
            Dict -> case emCarrierObj @obj @hom @t @etaTag @muTag @alg1 of
                Dict -> case emCarrierObj @obj @hom @t @etaTag @muTag @mid of
                    Dict -> case emCarrierObj @obj @hom @t @etaTag @muTag @alg2 of
                        Dict -> case evalEMSpecWith d3 g of
                            Reveal rg Refl -> case evalEMSpecWith d2 f of
                                Reveal rf Refl -> compSpec @_ @hom rg rf
evalEMSpecWith Dict (EMFreeMap (m :: hom a b)) =
    case emExtraDict @obj @hom @t @etaTag @muTag @(FreeEMAlg hom t muTag b) of
        Dict -> case domObj m of
            Dict -> fMapSpec @_ @_ @t @hom @hom m
evalEMSpecWith Dict (EMCounit @alg eqA eqM) =
    case eqA of
        Refl -> case eqM of
            HRefl -> emStructSpec @obj @hom @t @etaTag @muTag @alg
evalEMSpecWith _ (EMBase _ _ rm _) = rm

-- | Runtime evaluation of an 'EMCat' morphism to its underlying @hom@ morphism,
-- paired with 'Inspect'.
evalEMSpec ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2) =>
    foreach (f :: EMCat hom t etaTag muTag alg1 alg2) ->
    Inspect (EvalEM f)
evalEMSpec = evalEMSpecWith Dict

emHomLawCompStep ::
    forall {obj} {hom :: obj -> obj -> Type} (t :: Type) {c1 :: obj} {c2 :: obj} {c3 :: obj}.
    (GenCat hom, GenFunctor t hom hom, CatObj hom c1, CatObj hom c2, CatObj hom c3, CatObj hom (EObj t c1), CatObj hom (EObj t c2), CatObj hom (EObj t c3)) =>
    foreach (rg :: hom c2 c3) ->
    foreach (rf :: hom c1 c2) ->
    foreach (h1 :: hom (EObj t c1) c1) ->
    foreach (h2 :: hom (EObj t c2) c2) ->
    foreach (h3 :: hom (EObj t c3) c3) ->
    EqMor hom (EObj t c2) c3 (CompMor hom (EObj t c2) (EObj t c3) c3 h3 (FMap t hom hom c2 c3 rg)) (CompMor hom (EObj t c2) c2 c3 rg h2) ->
    EqMor hom (EObj t c1) c2 (CompMor hom (EObj t c1) (EObj t c2) c2 h2 (FMap t hom hom c1 c2 rf)) (CompMor hom (EObj t c1) c1 c2 rf h1) ->
    EqMor hom (EObj t c1) c3 (CompMor hom (EObj t c1) (EObj t c3) c3 h3 (FMap t hom hom c1 c3 (CompMor hom c1 c2 c3 rg rf))) (CompMor hom (EObj t c1) c1 c3 (CompMor hom c1 c2 c3 rg rf) h1)
emHomLawCompStep rg rf h1 h2 h3 sqG sqF =
    case fMapSpec @_ @_ @t @hom @hom rg of
        Reveal trg Refl -> case fMapSpec @_ @_ @t @hom @hom rf of
            Reveal trf Refl -> case compSpec @_ @hom h3 trg of
                Reveal h3Trg Refl -> case compSpec @_ @hom rg h2 of
                    Reveal rgH2 Refl -> case compSpec @_ @hom h2 trf of
                        Reveal h2Trf Refl -> case compSpec @_ @hom rf h1 of
                            Reveal rfH1 Refl ->
                                compCongRFMapComp @t h3 rg rf
                                    ~== eqSym (compAssocE h3 trg trf)
                                    ~== compCongL h3Trg rgH2 trf sqG
                                    ~== compAssocE rg h2 trf
                                    ~== compCongR rg h2Trf rfH1 sqF
                                    ~== eqSym (compAssocE rg rf h1)

emHomLawComp ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type} {alg3 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag) =>
    Dict (IsEMAlgebra hom t etaTag muTag alg3) ->
    foreach (g :: EMCat hom t etaTag muTag alg2 alg3) ->
    foreach (f :: EMCat hom t etaTag muTag alg1 alg2) ->
    EqMor
        hom
        (EObj t (EMCarrier alg1))
        (EMCarrier alg3)
        (CompMor hom (EObj t (EMCarrier alg1)) (EObj t (EMCarrier alg3)) (EMCarrier alg3) (EMStruct hom t alg3) (FMap t hom hom (EMCarrier alg1) (EMCarrier alg3) (CompMor hom (EMCarrier alg1) (EMCarrier alg2) (EMCarrier alg3) (EvalEM g) (EvalEM f))))
        (CompMor hom (EObj t (EMCarrier alg1)) (EMCarrier alg1) (EMCarrier alg3) (CompMor hom (EMCarrier alg1) (EMCarrier alg2) (EMCarrier alg3) (EvalEM g) (EvalEM f)) (EMStruct hom t alg1))
emHomLawComp d3@Dict g f =
    case emDomObj d3 g of
        d2@Dict -> case emDomObj d2 f of
            Dict -> case emCarrierObj @obj @hom @t @etaTag @muTag @alg1 of
                Dict -> case emCarrierObj @obj @hom @t @etaTag @muTag @alg2 of
                    Dict -> case emCarrierObj @obj @hom @t @etaTag @muTag @alg3 of
                        Dict -> case fObjDict @_ @_ @t @hom @hom @(EMCarrier alg1) of
                            Dict -> case fObjDict @_ @_ @t @hom @hom @(EMCarrier alg2) of
                                Dict -> case fObjDict @_ @_ @t @hom @hom @(EMCarrier alg3) of
                                    Dict -> case evalEMSpecWith d3 g of
                                        Reveal rg Refl -> case evalEMSpecWith d2 f of
                                            Reveal rf Refl -> case emStructSpec @obj @hom @t @etaTag @muTag @alg1 of
                                                Reveal h1 Refl -> case emStructSpec @obj @hom @t @etaTag @muTag @alg2 of
                                                    Reveal h2 Refl -> case emStructSpec @obj @hom @t @etaTag @muTag @alg3 of
                                                        Reveal h3 Refl ->
                                                            emHomLawCompStep @t rg rf h1 h2 h3 (emHomLawWith d3 g) (emHomLawWith d2 f)

emHomLawWith ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag) =>
    Dict (IsEMAlgebra hom t etaTag muTag alg2) ->
    foreach (f :: EMCat hom t etaTag muTag alg1 alg2) ->
    EqMor
        hom
        (EObj t (EMCarrier alg1))
        (EMCarrier alg2)
        (CompMor hom (EObj t (EMCarrier alg1)) (EObj t (EMCarrier alg2)) (EMCarrier alg2) (EMStruct hom t alg2) (FMap t hom hom (EMCarrier alg1) (EMCarrier alg2) (EvalEM f)))
        (CompMor hom (EObj t (EMCarrier alg1)) (EMCarrier alg1) (EMCarrier alg2) (EvalEM f) (EMStruct hom t alg1))
emHomLawWith Dict EMId =
    case emCarrierObj @obj @hom @t @etaTag @muTag @alg2 of
        Dict -> case fObjDict @_ @_ @t @hom @hom @(EMCarrier alg2) of
            Dict -> case emStructSpec @obj @hom @t @etaTag @muTag @alg2 of
                Reveal h Refl -> case idSpec @_ @hom @(EMCarrier alg2) of
                    Reveal idA Refl -> case fMapSpec @_ @_ @t @hom @hom idA of
                        Reveal tId Refl ->
                            compCongRId h tId (fMapId @_ @_ @t @hom @hom @(EMCarrier alg2))
                                ~== eqSym (idLeftE h)
emHomLawWith d3 (EMComp g f) = emHomLawComp d3 g f
emHomLawWith Dict (EMFreeMap (m :: hom a b)) =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad _ (MkGenNatTrans _ muNat) _ _ _ ->
            case emExtraDict @obj @hom @t @etaTag @muTag @(FreeEMAlg hom t muTag b) of
                Dict -> case domObj m of
                    Dict -> muNat m
emHomLawWith Dict (EMCounit @alg eqA eqM) =
    case eqA of
        Refl -> case eqM of
            HRefl -> emAssocLaw @obj @hom @t @etaTag @muTag @alg
emHomLawWith _ (EMBase _ _ _ homEq) = homEq

-- | Every morphism in 'EMCat' is an algebra homomorphism: @h2 . T f == f . h1@.
emHomLaw ::
    forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2) =>
    foreach (f :: EMCat hom t etaTag muTag alg1 alg2) ->
    EqMor
        hom
        (EObj t (EMCarrier alg1))
        (EMCarrier alg2)
        (CompMor hom (EObj t (EMCarrier alg1)) (EObj t (EMCarrier alg2)) (EMCarrier alg2) (EMStruct hom t alg2) (FMap t hom hom (EMCarrier alg1) (EMCarrier alg2) (EvalEM f)))
        (CompMor hom (EObj t (EMCarrier alg1)) (EMCarrier alg1) (EMCarrier alg2) (EvalEM f) (EMStruct hom t alg1))
emHomLaw = emHomLawWith Dict

-- | Morphism equivalence in 'EMCat', defined by equivalence of underlying @hom@ morphisms.
type EMCatEq ::
    forall {obj}.
    forall (hom :: obj -> obj -> Type) ->
    forall (t :: Type) ->
    forall (etaTag :: Type) ->
    forall (muTag :: Type) ->
    forall (alg1 :: Type) ->
    forall (alg2 :: Type) ->
    EMCat hom t etaTag muTag alg1 alg2 ->
    EMCat hom t etaTag muTag alg1 alg2 ->
    Type
data EMCatEq hom t etaTag muTag alg1 alg2 f g where
    MkEMCatEq ::
        forall {obj} {hom :: obj -> obj -> Type} {t :: Type} {etaTag :: Type} {muTag :: Type} {alg1 :: Type} {alg2 :: Type}
               {f :: EMCat hom t etaTag muTag alg1 alg2}
               {g :: EMCat hom t etaTag muTag alg1 alg2}.
        EqMor hom (EMCarrier alg1) (EMCarrier alg2) (EvalEM f) (EvalEM g) ->
        EMCatEq hom t etaTag muTag alg1 alg2 f g

type instance CatObj (EMCat hom t etaTag muTag) alg = IsEMAlgebra hom t etaTag muTag alg
type instance MorEq (EMCat hom t etaTag muTag) alg1 alg2 f g = EMCatEq hom t etaTag muTag alg1 alg2 f g
type instance IdMor (EMCat hom t etaTag muTag) alg = EMId @alg
type instance CompMor (EMCat hom t etaTag muTag) alg1 alg2 alg3 g f = EMComp g f

emEqRefl ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {alg1 :: Type} {alg2 :: Type}
           {f :: EMCat hom t etaTag muTag alg1 alg2}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2) =>
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 f f
emEqRefl =
    case emCarrierObj @_ @hom @t @etaTag @muTag @alg1 of
        Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg2 of
            Dict -> MkEqMor (MkEMCatEq eqRefl)

emEqSym ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {alg1 :: Type} {alg2 :: Type}
           {f :: EMCat hom t etaTag muTag alg1 alg2} {g :: EMCat hom t etaTag muTag alg1 alg2}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2) =>
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 f g ->
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 g f
emEqSym (MkEqMor (MkEMCatEq e)) =
    case emCarrierObj @_ @hom @t @etaTag @muTag @alg1 of
        Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg2 of
            Dict -> MkEqMor (MkEMCatEq (eqSym e))

emEqTrans ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {alg1 :: Type} {alg2 :: Type}
           {f :: EMCat hom t etaTag muTag alg1 alg2} {g :: EMCat hom t etaTag muTag alg1 alg2} {h :: EMCat hom t etaTag muTag alg1 alg2}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2) =>
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 f g ->
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 g h ->
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 f h
emEqTrans (MkEqMor (MkEMCatEq e1)) (MkEqMor (MkEMCatEq e2)) =
    case emCarrierObj @_ @hom @t @etaTag @muTag @alg1 of
        Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg2 of
            Dict -> MkEqMor (MkEMCatEq (eqTrans e1 e2))

emCompCong ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {alg1 :: Type} {alg2 :: Type} {alg3 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2, IsEMAlgebra hom t etaTag muTag alg3) =>
    foreach (g1 :: EMCat hom t etaTag muTag alg2 alg3) ->
    foreach (g2 :: EMCat hom t etaTag muTag alg2 alg3) ->
    foreach (f1 :: EMCat hom t etaTag muTag alg1 alg2) ->
    foreach (f2 :: EMCat hom t etaTag muTag alg1 alg2) ->
    EqMor (EMCat hom t etaTag muTag) alg2 alg3 g1 g2 ->
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 f1 f2 ->
    EqMor (EMCat hom t etaTag muTag) alg1 alg3 (EMComp g1 f1) (EMComp g2 f2)
emCompCong g1 g2 f1 f2 (MkEqMor (MkEMCatEq eqG)) (MkEqMor (MkEMCatEq eqF)) =
    case emCarrierObj @_ @hom @t @etaTag @muTag @alg1 of
        Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg2 of
            Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg3 of
                Dict -> case evalEMSpec g1 of
                    Reveal rg1 Refl -> case evalEMSpec g2 of
                        Reveal rg2 Refl -> case evalEMSpec f1 of
                            Reveal rf1 Refl -> case evalEMSpec f2 of
                                Reveal rf2 Refl -> MkEqMor (MkEMCatEq (compCong rg1 rg2 rf1 rf2 eqG eqF))

emIdLeft ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {alg1 :: Type} {alg2 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2) =>
    foreach (f :: EMCat hom t etaTag muTag alg1 alg2) ->
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 (EMComp (EMId @alg2) f) f
emIdLeft f =
    case emCarrierObj @_ @hom @t @etaTag @muTag @alg1 of
        Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg2 of
            Dict -> case evalEMSpec f of
                Reveal rf Refl -> MkEqMor (MkEMCatEq (idLeftE rf))

emIdRight ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {alg1 :: Type} {alg2 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2) =>
    foreach (f :: EMCat hom t etaTag muTag alg1 alg2) ->
    EqMor (EMCat hom t etaTag muTag) alg1 alg2 (EMComp f (EMId @alg1)) f
emIdRight f =
    case emCarrierObj @_ @hom @t @etaTag @muTag @alg1 of
        Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg2 of
            Dict -> case evalEMSpec f of
                Reveal rf Refl -> MkEqMor (MkEMCatEq (idRightE rf))

emCompAssoc ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) {alg1 :: Type} {alg2 :: Type} {alg3 :: Type} {alg4 :: Type}.
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag, IsEMAlgebra hom t etaTag muTag alg1, IsEMAlgebra hom t etaTag muTag alg2, IsEMAlgebra hom t etaTag muTag alg3, IsEMAlgebra hom t etaTag muTag alg4) =>
    foreach (h :: EMCat hom t etaTag muTag alg3 alg4) ->
    foreach (g :: EMCat hom t etaTag muTag alg2 alg3) ->
    foreach (f :: EMCat hom t etaTag muTag alg1 alg2) ->
    EqMor (EMCat hom t etaTag muTag) alg1 alg4 (EMComp (EMComp h g) f) (EMComp h (EMComp g f))
emCompAssoc h g f =
    case emCarrierObj @_ @hom @t @etaTag @muTag @alg1 of
        Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg2 of
            Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg3 of
                Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg4 of
                    Dict -> case evalEMSpec h of
                        Reveal rh Refl -> case evalEMSpec g of
                            Reveal rg Refl -> case evalEMSpec f of
                                Reveal rf Refl -> MkEqMor (MkEMCatEq (compAssocE rh rg rf))

instance (PropagatesObj hom, KnownCatMonad hom t etaTag muTag) => GenCat (EMCat hom t etaTag muTag) where
    idSpec = Reveal EMId Refl
    compSpec g f = Reveal (EMComp g f) Refl
    eqRefl = emEqRefl @hom @t @etaTag @muTag
    eqSym = emEqSym @hom @t @etaTag @muTag
    eqTrans = emEqTrans @hom @t @etaTag @muTag
    compCong = emCompCong @hom @t @etaTag @muTag
    idLeftE = emIdLeft @hom @t @etaTag @muTag
    idRightE = emIdRight @hom @t @etaTag @muTag
    compAssocE = emCompAssoc @hom @t @etaTag @muTag

-- | Free Eilenberg-Moore algebra functor @F^T : C -> C^T@.
data EMFreeF (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type)

type instance FObj (EMFreeF hom t etaTag muTag) a = FreeEMAlg hom t muTag a
type instance FMap (EMFreeF hom t etaTag muTag) hom (EMCat hom t etaTag muTag) a b m = EMFreeMap m
type instance FunctorExtra (EMFreeF hom t etaTag muTag) hom (EMCat hom t etaTag muTag) = (PropagatesObj hom, KnownCatMonad hom t etaTag muTag)

instance (PropagatesObj hom, KnownCatMonad hom t etaTag muTag) => GenFunctor (EMFreeF hom t etaTag muTag) hom (EMCat hom t etaTag muTag) where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec m = Reveal (EMFreeMap m) Refl
    fMapCong m1 m2 eqM = MkEqMor (MkEMCatEq (fMapCong @_ @_ @t @hom @hom m1 m2 eqM))
    fMapId @a = MkEqMor (MkEMCatEq (fMapId @_ @_ @t @hom @hom @a))
    fMapComp g f = MkEqMor (MkEMCatEq (fMapComp @_ @_ @t @hom @hom g f))

-- | Forgetful Eilenberg-Moore functor @U^T : C^T -> C@.
data EMForgetF (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type)

type instance FObj (EMForgetF hom t etaTag muTag) alg = EMCarrier alg
type instance FMap (EMForgetF hom t etaTag muTag) (EMCat hom t etaTag muTag) hom alg1 alg2 f = EvalEM f
type instance FunctorExtra (EMForgetF hom t etaTag muTag) (EMCat hom t etaTag muTag) hom = (PropagatesObj hom, KnownCatMonad hom t etaTag muTag)

instance (PropagatesObj hom, KnownCatMonad hom t etaTag muTag) => GenFunctor (EMForgetF hom t etaTag muTag) (EMCat hom t etaTag muTag) hom where
    fExtraDict = Dict
    fObjDict @alg = emCarrierObj @_ @hom @t @etaTag @muTag @alg
    fMapSpec = evalEMSpec
    fMapCong _ _ (MkEqMor (MkEMCatEq eqF)) = eqF
    fMapId @alg =
        case emCarrierObj @_ @hom @t @etaTag @muTag @alg of
            Dict -> eqRefl
    fMapComp @alg1 @_ @alg3 _ _ =
        case emCarrierObj @_ @hom @t @etaTag @muTag @alg1 of
            Dict -> case emCarrierObj @_ @hom @t @etaTag @muTag @alg3 of
                Dict -> eqRefl

-- | Unit natural transformation tag for the Eilenberg-Moore adjunction.
data EMUnitNT (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type)

type instance
    NtComp
        (EMUnitNT hom t etaTag muTag)
        hom
        hom
        IdF
        (CompF (EMForgetF hom t etaTag muTag) (EMFreeF hom t etaTag muTag) (EMCat hom t etaTag muTag))
        a =
        NtComp etaTag hom hom IdF t a

-- | Counit natural transformation tag for the Eilenberg-Moore adjunction.
data EMCounitNT (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type)

type instance
    NtComp
        (EMCounitNT hom t etaTag muTag)
        (EMCat hom t etaTag muTag)
        (EMCat hom t etaTag muTag)
        (CompF (EMFreeF hom t etaTag muTag) (EMForgetF hom t etaTag muTag) hom)
        IdF
        alg =
        EMCounit @alg @(EMCarrier alg) @(EMStruct hom t alg) Refl HRefl

revealEMCounit ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type) (alg :: Type).
    Inspect (EMCounit @alg @(EMCarrier alg) @(EMStruct hom t alg) Refl HRefl :: EMCat hom t etaTag muTag (FreeEMAlg hom t muTag (EMCarrier alg)) alg)
revealEMCounit = Reveal (EMCounit Refl HRefl) Refl

-- | Eilenberg-Moore adjunction @F^T -| U^T@ splitting any monad @(t, etaTag, muTag)@.
emAdjunction ::
    forall {obj} (hom :: obj -> obj -> Type) (t :: Type) (etaTag :: Type) (muTag :: Type).
    (PropagatesObj hom, KnownCatMonad hom t etaTag muTag) =>
    Adjunction
        hom
        (EMCat hom t etaTag muTag)
        (EMFreeF hom t etaTag muTag)
        (EMForgetF hom t etaTag muTag)
        (EMUnitNT hom t etaTag muTag)
        (EMCounitNT hom t etaTag muTag)
emAdjunction =
    case catMonad @obj @hom @t @etaTag @muTag of
        MkCatMonad (MkGenNatTrans etaC etaNat) _ _ rightLaw _ ->
            MkAdjunction
                (MkGenNatTrans etaC etaNat)
                ( MkGenNatTrans
                    (\ @alg -> revealEMCounit @hom @t @etaTag @muTag @alg)
                    (\ @_ @_ f -> MkEqMor (MkEMCatEq (emHomLaw f)))
                )
                (\ @a -> MkEqMor (MkEMCatEq (rightLaw @a)))
                (\ @alg -> emUnitLaw @obj @hom @t @etaTag @muTag @alg)

-- ---------------------------------------------------------------------------
-- Concrete verified monads, comonads, and endofunctor monoids
-- ---------------------------------------------------------------------------

-- | Unit tag for the identity monad @IdF@.
data IdMonadEtaNT

-- | Multiplication tag for the identity monad @IdF@.
data IdMonadMuNT

type instance NtComp IdMonadEtaNT hom hom IdF IdF a = IdMor hom a
type instance NtComp IdMonadMuNT hom hom (CompF IdF IdF hom) IdF a = IdMor hom a

-- | Verified identity monad on any setoid-enriched category @hom@.
idMonad :: forall {obj} (hom :: obj -> obj -> Type). (GenCat hom) => CatMonad hom IdF IdMonadEtaNT IdMonadMuNT
idMonad =
    MkCatMonad
        (MkGenNatTrans (\ @a -> idSpec @_ @hom @a) (\ @_ @_ k -> idLeftE k ~== eqSym (idRightE k)))
        (MkGenNatTrans (\ @a -> idSpec @_ @hom @a) (\ @_ @_ k -> idLeftE k ~== eqSym (idRightE k)))
        (\ @a -> case idSpec @_ @hom @a of Reveal ia Refl -> idLeftE ia)
        (\ @a -> case idSpec @_ @hom @a of Reveal ia Refl -> idLeftE ia)
        (\ @_ -> eqRefl)

-- | The identity monad viewed as a monoid object in @EndoCat hom@.
idMonoidInEndo :: forall {obj} (hom :: obj -> obj -> Type). (GenCat hom) => EndoMonoid hom IdF IdMonadEtaNT IdMonadMuNT
idMonoidInEndo = monadToMonoidInEndofunctors (idMonad @hom)

-- | Unit tag @Just@ for the 'Maybe' monad on 'HaskCat'.
data MaybeEtaNT

-- | Multiplication tag @joinMaybe@ for the 'Maybe' monad on 'HaskCat'.
data MaybeMuNT

type instance NtComp MaybeEtaNT HaskCat HaskCat IdF HaskMaybeF a = HaskJust
type instance NtComp MaybeMuNT HaskCat HaskCat (CompF HaskMaybeF HaskMaybeF HaskCat) HaskMaybeF a = HaskJoinMaybe

maybeMuNat ::
    forall {a} {b}.
    foreach (m :: HaskCat a b) ->
    foreach (mmx :: Maybe (Maybe a)) ->
    EvalHask (HaskComp HaskJoinMaybe (HaskMapMaybe (HaskMapMaybe m))) mmx
        :~: EvalHask (HaskComp (HaskMapMaybe m) HaskJoinMaybe) mmx
maybeMuNat _ Nothing = Refl
maybeMuNat _ (Just Nothing) = Refl
maybeMuNat _ (Just (Just _)) = Refl

maybeRightUnit ::
    forall a.
    foreach (mx :: Maybe a) ->
    EvalHask (HaskComp HaskJoinMaybe (HaskMapMaybe HaskJust)) mx :~: mx
maybeRightUnit Nothing = Refl
maybeRightUnit (Just _) = Refl

maybeAssoc ::
    forall a.
    foreach (mmmx :: Maybe (Maybe (Maybe a))) ->
    EvalHask (HaskComp HaskJoinMaybe HaskJoinMaybe) mmmx
        :~: EvalHask (HaskComp HaskJoinMaybe (HaskMapMaybe HaskJoinMaybe)) mmmx
maybeAssoc Nothing = Refl
maybeAssoc (Just Nothing) = Refl
maybeAssoc (Just (Just Nothing)) = Refl
maybeAssoc (Just (Just (Just _))) = Refl

-- | Verified 'Maybe' monad on 'HaskCat'.
maybeMonad :: CatMonad HaskCat HaskMaybeF MaybeEtaNT MaybeMuNT
maybeMonad =
    MkCatMonad
        (MkGenNatTrans (\ @_ -> Reveal HaskJust Refl) (\ @_ @_ _ -> MkEqMor (MkHaskCatEq (\_ -> Refl))))
        (MkGenNatTrans (\ @_ -> Reveal HaskJoinMaybe Refl) (\ @_ @_ m -> MkEqMor (MkHaskCatEq (maybeMuNat m))))
        (\ @_ -> MkEqMor (MkHaskCatEq (\_ -> Refl)))
        (\ @_ -> MkEqMor (MkHaskCatEq maybeRightUnit))
        (\ @_ -> MkEqMor (MkHaskCatEq maybeAssoc))

-- | The 'Maybe' monad viewed as a monoid object in @EndoCat HaskCat@.
maybeMonoidInEndo :: EndoMonoid HaskCat HaskMaybeF MaybeEtaNT MaybeMuNT
maybeMonoidInEndo = monadToMonoidInEndofunctors maybeMonad

instance KnownCatMonad HaskCat HaskMaybeF MaybeEtaNT MaybeMuNT where
    catMonad = maybeMonad

-- | Unit tag @singleton@ for the list monad on 'HaskCat'.
data ListEtaNT

-- | Multiplication tag @concat@ for the list monad on 'HaskCat'.
data ListMuNT

type instance NtComp ListEtaNT HaskCat HaskCat IdF HaskListF a = HaskSingleton
type instance NtComp ListMuNT HaskCat HaskCat (CompF HaskListF HaskListF HaskCat) HaskListF a = HaskConcat

listAppendNilRight :: forall a. foreach (xs :: [a]) -> (xs ++ '[]) :~: xs
listAppendNilRight [] = Refl
listAppendNilRight (x : xs) = cong (x :) (listAppendNilRight xs)

listAppendAssoc :: forall a. foreach (xs :: [a]) -> foreach (ys :: [a]) -> foreach (zs :: [a]) -> ((xs ++ ys) ++ zs) :~: (xs ++ (ys ++ zs))
listAppendAssoc [] _ _ = Refl
listAppendAssoc (x : xs) ys zs = cong (x :) (listAppendAssoc xs ys zs)

mapAppendDist ::
    forall {a} {b}.
    foreach (m :: HaskCat a b) ->
    foreach (xs :: [a]) ->
    foreach (ys :: [a]) ->
    EvalHask (HaskMapList m) (xs ++ ys) :~: (EvalHask (HaskMapList m) xs ++ EvalHask (HaskMapList m) ys)
mapAppendDist _ [] _ = Refl
mapAppendDist m (x : xs) ys =
    case evalHaskSpec m x of
        Reveal mx Refl -> cong (mx :) (mapAppendDist m xs ys)

revealHaskConcat :: forall a. Inspect (HaskConcat :: HaskCat [[a]] [a])
revealHaskConcat = Reveal HaskConcat Refl

revealHaskMapList :: forall {a} {b}. foreach (m :: HaskCat a b) -> Inspect (HaskMapList m)
revealHaskMapList m = Reveal (HaskMapList m) Refl

concatAppendDist ::
    forall a.
    foreach (xss :: [[a]]) ->
    foreach (yss :: [[a]]) ->
    EvalHask HaskConcat (xss ++ yss) :~: (EvalHask HaskConcat xss ++ EvalHask HaskConcat yss)
concatAppendDist [] _ = Refl
concatAppendDist (xs : xss) yss =
    case revealHaskConcat @a of
        Reveal hc Refl -> case evalHaskSpec hc xss of
            Reveal cxss Refl -> case evalHaskSpec hc yss of
                Reveal cyss Refl ->
                    trans
                        (cong (xs ++) (concatAppendDist xss yss))
                        (sym (listAppendAssoc xs cxss cyss))

listMuNat ::
    forall {a} {b}.
    foreach (m :: HaskCat a b) ->
    foreach (xss :: [[a]]) ->
    EvalHask (HaskComp HaskConcat (HaskMapList (HaskMapList m))) xss
        :~: EvalHask (HaskComp (HaskMapList m) HaskConcat) xss
listMuNat _ [] = Refl
listMuNat m (xs : xss) =
    case revealHaskMapList m of
        Reveal mlm Refl -> case revealHaskConcat @a of
            Reveal hc Refl -> case evalHaskSpec mlm xs of
                Reveal mxs Refl -> case evalHaskSpec hc xss of
                    Reveal cxss Refl ->
                        trans
                            (cong (mxs ++) (listMuNat m xss))
                            (sym (mapAppendDist m xs cxss))

listRightUnit ::
    forall a.
    foreach (xs :: [a]) ->
    EvalHask (HaskComp HaskConcat (HaskMapList HaskSingleton)) xs :~: xs
listRightUnit [] = Refl
listRightUnit (x : xs) = cong (x :) (listRightUnit xs)

listAssoc ::
    forall a.
    foreach (xsss :: [[[a]]]) ->
    EvalHask (HaskComp HaskConcat HaskConcat) xsss
        :~: EvalHask (HaskComp HaskConcat (HaskMapList HaskConcat)) xsss
listAssoc [] = Refl
listAssoc (xss : xsss) =
    case revealHaskConcat @a of
        Reveal hc1 Refl -> case revealHaskConcat @[a] of
            Reveal hc2 Refl -> case evalHaskSpec hc1 xss of
                Reveal cxss Refl -> case evalHaskSpec hc2 xsss of
                    Reveal cxsss Refl ->
                        trans
                            (concatAppendDist xss cxsss)
                            (cong (cxss ++) (listAssoc xsss))

-- | Verified list monad on 'HaskCat'.
listMonad :: CatMonad HaskCat HaskListF ListEtaNT ListMuNT
listMonad =
    MkCatMonad
        (MkGenNatTrans (\ @_ -> Reveal HaskSingleton Refl) (\ @_ @_ _ -> MkEqMor (MkHaskCatEq (\_ -> Refl))))
        (MkGenNatTrans (\ @_ -> Reveal HaskConcat Refl) (\ @_ @_ m -> MkEqMor (MkHaskCatEq (listMuNat m))))
        (\ @_ -> MkEqMor (MkHaskCatEq listAppendNilRight))
        (\ @_ -> MkEqMor (MkHaskCatEq listRightUnit))
        (\ @_ -> MkEqMor (MkHaskCatEq listAssoc))

-- | The list monad viewed as a monoid object in @EndoCat HaskCat@.
listMonoidInEndo :: EndoMonoid HaskCat HaskListF ListEtaNT ListMuNT
listMonoidInEndo = monadToMonoidInEndofunctors listMonad

instance KnownCatMonad HaskCat HaskListF ListEtaNT ListMuNT where
    catMonad = listMonad

-- | Unit tag for the setoid reader monad @ExpSetoid d@ on 'SetoidHom'.
data ReaderEtaNT (d :: Type)

-- | Multiplication tag for the setoid reader monad @ExpSetoid d@ on 'SetoidHom'.
data ReaderMuNT (d :: Type)

type instance NtComp (ReaderEtaNT d) SetoidHom SetoidHom IdF (SetoidExpF d) a = SetoidReaderUnit
type instance NtComp (ReaderMuNT d) SetoidHom SetoidHom (CompF (SetoidExpF d) (SetoidExpF d) SetoidHom) (SetoidExpF d) a = SetoidReaderJoin

-- | Verified reader monad @ExpSetoid d@ on 'SetoidHom'.
readerMonad :: forall (d :: Type). CatMonad SetoidHom (SetoidExpF d) (ReaderEtaNT d) (ReaderMuNT d)
readerMonad =
    MkCatMonad
        ( MkGenNatTrans
            (\ @_ -> Reveal SetoidReaderUnit Refl)
            (\ @_ @b _ -> MkEqMor (MkSetoidHomEq (\_ -> MkEqS (MkSetoidFunEq (\_ -> sRefl @b)))))
        )
        ( MkGenNatTrans
            (\ @_ -> Reveal SetoidReaderJoin Refl)
            (\ @_ @b _ -> MkEqMor (MkSetoidHomEq (\_ -> MkEqS (MkSetoidFunEq (\_ -> sRefl @b)))))
        )
        (\ @a -> MkEqMor (MkSetoidHomEq (\_ -> MkEqS (MkSetoidFunEq (\_ -> sRefl @a)))))
        (\ @a -> MkEqMor (MkSetoidHomEq (\_ -> MkEqS (MkSetoidFunEq (\_ -> sRefl @a)))))
        (\ @a -> MkEqMor (MkSetoidHomEq (\_ -> MkEqS (MkSetoidFunEq (\_ -> sRefl @a)))))

-- | The reader monad viewed as a monoid object in @EndoCat SetoidHom@.
readerMonoidInEndo :: forall (d :: Type). EndoMonoid SetoidHom (SetoidExpF d) (ReaderEtaNT d) (ReaderMuNT d)
readerMonoidInEndo = monadToMonoidInEndofunctors (readerMonad @d)

instance KnownCatMonad SetoidHom (SetoidExpF d) (ReaderEtaNT d) (ReaderMuNT d) where
    catMonad = readerMonad @d

-- | Counit tag @snd@ for the product comonad @(e, -)@ on 'HaskCat'.
data PairEpsNT (e :: Type)

-- | Comultiplication tag @dup@ for the product comonad @(e, -)@ on 'HaskCat'.
data PairDupNT (e :: Type)

type instance NtComp (PairEpsNT e) HaskCat HaskCat (HaskPairF e) IdF a = HaskSnd
type instance NtComp (PairDupNT e) HaskCat HaskCat (HaskPairF e) (CompF (HaskPairF e) (HaskPairF e) HaskCat) a = HaskDupPair

pairEpsNat ::
    forall {e} {a} {b}.
    foreach (m :: HaskCat a b) ->
    foreach (p :: (e, a)) ->
    EvalHask (HaskComp m HaskSnd) p :~: EvalHask (HaskComp HaskSnd (HaskMapPair m)) p
pairEpsNat _ (_, _) = Refl

pairDupNat ::
    forall {e} {a} {b}.
    foreach (m :: HaskCat a b) ->
    foreach (p :: (e, a)) ->
    EvalHask (HaskComp HaskDupPair (HaskMapPair m)) p
        :~: EvalHask (HaskComp (HaskMapPair (HaskMapPair m)) HaskDupPair) p
pairDupNat _ (_, _) = Refl

pairLeftCounit ::
    forall {e} {a}.
    foreach (p :: (e, a)) ->
    EvalHask (HaskComp HaskSnd HaskDupPair) p :~: p
pairLeftCounit (_, _) = Refl

pairRightCounit ::
    forall {e} {a}.
    foreach (p :: (e, a)) ->
    EvalHask (HaskComp (HaskMapPair HaskSnd) HaskDupPair) p :~: p
pairRightCounit (_, _) = Refl

pairCoassoc ::
    forall {e} {a}.
    foreach (p :: (e, a)) ->
    EvalHask (HaskComp HaskDupPair HaskDupPair) p
        :~: EvalHask (HaskComp (HaskMapPair HaskDupPair) HaskDupPair) p
pairCoassoc (_, _) = Refl

-- | Verified product comonad @(e, -)@ on 'HaskCat'.
pairComonad :: forall (e :: Type). CatComonad HaskCat (HaskPairF e) (PairEpsNT e) (PairDupNT e)
pairComonad =
    MkCatComonad
        (MkGenNatTrans (\ @_ -> Reveal HaskSnd Refl) (\ @_ @_ m -> MkEqMor (MkHaskCatEq (\p -> sym (pairEpsNat m p)))))
        (MkGenNatTrans (\ @_ -> Reveal HaskDupPair Refl) (\ @_ @_ m -> MkEqMor (MkHaskCatEq (pairDupNat m))))
        (\ @_ -> MkEqMor (MkHaskCatEq pairLeftCounit))
        (\ @_ -> MkEqMor (MkHaskCatEq pairRightCounit))
        (\ @_ -> MkEqMor (MkHaskCatEq pairCoassoc))

