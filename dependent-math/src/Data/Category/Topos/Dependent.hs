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

{- | Monomorphisms, finite limits, Cartesian closed categories, subobject
classifiers, elementary topoi, internal logic, and Heyting algebras in
Dependent Haskell: monomorphisms ('IsMono') with closure lemmas and pullback
stability; finite limits ('HasFiniteLimits') and the derivation of pullbacks
from binary products and equalizers ('finiteLimitsGivePullbacks'); exponentials
('Exponential') with uniqueness up to canonical isomorphism
('exponentialUnique') and Cartesian closed categories ('CCC'), including a full
axiom-free Cartesian closed structure on 'SetoidHom' ('setoidCCC'); subobject
classifiers ('SubobjectClassifier') with uniqueness up to canonical isomorphism
via pullback pasting ('subobjectClassifierUnique'); elementary topoi
('ElementaryTopos') with general internal-logic morphisms ('toposEquality',
'toposAnd', 'toposImp', 'toposPowerObj'); constructive Heyting algebras
('HeytingAlgebra') with verified intuitionistic theorems, a constructive
proposition setoid ('PropSetoid') with characteristic morphisms for setoid
monomorphisms, a verified Boolean algebra on 'Bool', and a concrete verified
elementary topos on the terminal category ('unitElementaryTopos').
-}
module Data.Category.Topos.Dependent (
    -- * Monomorphisms
    IsMono (..),
    idIsMono,
    compIsMono,
    isoIsMono,
    terminalDomainIsMono,
    equalizerIsMono,
    pullbackPreservesMono,
    diagIsMono,

    -- * Finite limits and derived pullbacks
    SomeTerminal (..),
    SomeBinProduct (..),
    SomeEqualizer (..),
    SomePullback (..),
    HasFiniteLimits (..),
    finiteLimitsGivePullbacks,
    setoidHasFiniteLimits,

    -- * Exponentials and Cartesian closed categories
    ExpMediator (..),
    Exponential (..),
    SomeExponential (..),
    exponentialUnique,
    CCC (..),
    ExpElem (..),
    EvalExpElem,
    ExpElemEq (..),
    ExpObjSetoid,
    setoidExponential,
    setoidCCC,

    -- * Subobject classifiers and elementary topoi
    ClassifyResult (..),
    SubobjectClassifier (..),
    subobjectClassifierUnique,
    ElementaryTopos (..),

    -- * Internal logic in any elementary topos
    ToposEqResult (..),
    toposEquality,
    ToposBinaryOp (..),
    toposAnd,
    toposImp,
    ToposPowerResult (..),
    toposPowerObj,

    -- * Heyting algebras and intuitionistic logic
    HTop,
    HBot,
    HMeet,
    HJoin,
    HImp,
    HNeg,
    HEquiv (..),
    HeytingAlgebra (..),
    heytingModusPonens,
    heytingDoubleNegIntro,
    heytingTripleNeg,
    heytingNonContradiction,
    heytingDeMorganOr,
    heytingDeMorganAndWeak,
    heytingContrapositive,
    heytingMeetDistributesOverJoin,

    -- * Concrete Heyting algebras and setoid truth values
    BoolForm (..),
    BVal (..),
    bDecide,
    BoolHeyting,
    BoolLE (..),
    boolHeytingAlgebra,
    boolExcludedMiddle,
    boolDoubleNegElim,
    InImage (..),
    PropElem (..),
    PropHolds (..),
    PropIff (..),
    PropEntails (..),
    PropSetoid,
    PropHeyting,
    propHeytingAlgebra,
    PropCharSquare (..),
    withPropTrue,
    propCharMor,
    SplitMono (..),
    splitMonoIsMono,
    splitMonoClassify,

    -- * Concrete verified elementary topos (the terminal category)
    UnitCat (..),
    UnitCatEq (..),
    unitTerminal,
    unitProduct,
    unitEqualizer,
    unitHasFiniteLimits,
    unitCCC,
    unitSubobjectClassifier,
    unitElementaryTopos,
) where

import Data.Category.Dependent (CompMor, IdMor, MorEq)
import Data.Category.Functor.Dependent (
    CatObj,
    Dict (..),
    EqMor (..),
    GenCat (..),
    GenCatIso (..),
    IsGenCatIso (..),
    PropagatesObj (..),
    compCongL,
    compCongR,
    (~==),
 )
import Data.Category.Limits.Dependent (
    BinProduct (..),
    BinProductAt (..),
    Equalizer (..),
    EqualizerAt (..),
    EqualizerMediator (..),
    ProductMediator (..),
    Pullback (..),
    PullbackMediator (..),
    Terminal (..),
    TerminalMor (..),
    productEq,
    pullbackEq,
    pullbackPasting,
    setoidEqualizer,
    setoidProduct,
    setoidTerminal,
 )
import Data.Category.Yoneda.Dependent (
    ApplySH,
    ApplySetoidTag,
    DiscreteSetoid,
    EqS (..),
    FstP,
    IsSetoid (..),
    ProdSetoid,
    ProdSetoidEq (..),
    SCarrier,
    SEq,
    SetoidExtra,
    SetoidHom (..),
    SetoidHomEq (..),
    SetoidOp (..),
    SndP,
    applySHSpec,
    respectsSH,
    setoidDomObj,
    (~==~),
 )
import Data.Decision (Void, absurd)
import Data.Kind (Type)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Prelude (Bool (..), Either (..))

{- Note [Axiom-free Cartesian closure and elementary topoi]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In a setoid-enriched category, exponentials and subobject classifiers are
stated purely via universal properties and 'EqMor' without assuming function
extensionality, propositional extensionality, or choice.

For 'SetoidHom', 'ExpObjSetoid a b' represents elements of @b^a@ via 'ExpElem',
which supports both direct homomorphisms ('MkExpHom') and curried morphisms
@h :: SetoidHom (ProdSetoid x a) b@ evaluated at a context value @z :: SCarrier x@
('MkExpCurry'). Equivalence is pointwise ('ExpElemEq'). This gives a full
general 'CCC SetoidHom' ('setoidCCC') valid for arbitrary binary products.

Uniqueness of the subobject classifier ('subobjectClassifierUnique') is proved
by pasting the two classifying pullback squares with 'pullbackPasting' and
applying uniqueness of the classifying morphism of @true@.
-}

-- ---------------------------------------------------------------------------
-- Internal composition helpers
-- ---------------------------------------------------------------------------

{-# NOINLINE withSetoidOp #-}
withSetoidOp ::
    forall {tag :: Type} {s :: Type} {t :: Type} {r :: Type}.
    SetoidOp tag s t ->
    (forall (op' :: SetoidOp tag s t). foreach (m :: SetoidHom s t) -> (m :~: SetoidBase op') -> r) ->
    r
withSetoidOp op k = case Reveal op Refl of
    Reveal op' Refl -> k (SetoidBase op') Refl

compStepL ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d) =>
    foreach (p :: hom c d) ->
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    foreach (q :: hom b d) ->
    foreach (r :: hom a d) ->
    EqMor hom b d (CompMor hom b c d p g) q ->
    EqMor hom a d (CompMor hom a b d q f) r ->
    EqMor hom a d (CompMor hom a c d p (CompMor hom a b c g f)) r
compStepL p g f q _ eq1 eq2 =
    case compSpec @_ @hom p g of
        Reveal pg Refl ->
            eqSym (compAssocE p g f) ~== compCongL pg q f eq1 ~== eq2

-- ---------------------------------------------------------------------------
-- Monomorphisms
-- ---------------------------------------------------------------------------

-- | Witness that morphism @m :: hom s x@ is a monomorphism (left-cancellable).
data IsMono (hom :: obj -> obj -> Type) (s :: obj) (x :: obj) (m :: hom s x) where
    -- | Construct a monomorphism witness from left cancellation.
    MkIsMono ::
        forall {obj} {hom :: obj -> obj -> Type} {s :: obj} {x :: obj} {m :: hom s x}.
        (GenCat hom, CatObj hom s, CatObj hom x) =>
        ( forall (z :: obj).
          (CatObj hom z) =>
          foreach (f :: hom z s) ->
          foreach (g :: hom z s) ->
          EqMor hom z x (CompMor hom z s x m f) (CompMor hom z s x m g) ->
          EqMor hom z s f g
        ) ->
        IsMono hom s x m

-- | Every identity morphism is a monomorphism.
idIsMono ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj}.
    (GenCat hom, CatObj hom a) =>
    IsMono hom a a (IdMor hom a)
idIsMono =
    MkIsMono (\f g eq -> eqSym (idLeftE f) ~== eq ~== idLeftE g)

-- | The composite of two monomorphisms is a monomorphism.
compIsMono ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}.
    (CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    IsMono hom b c g ->
    IsMono hom a b f ->
    IsMono hom a c (CompMor hom a b c g f)
compIsMono g f (MkIsMono monoG) (MkIsMono monoF) =
    MkIsMono
        ( \u v eq ->
            case compSpec @_ @hom f u of
                Reveal fu Refl -> case compSpec @_ @hom f v of
                    Reveal fv Refl ->
                        monoF u v (monoG fu fv (eqSym (compAssocE g f u) ~== eq ~== compAssocE g f v))
        )

-- | Every isomorphism is a monomorphism.
isoIsMono ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    foreach (to :: hom a b) ->
    foreach (from :: hom b a) ->
    IsGenCatIso hom a b to from ->
    IsMono hom a b to
isoIsMono to from (MkIsGenCatIso lInv _) =
    MkIsMono
        ( \u v eq ->
            case compSpec @_ @hom to u of
                Reveal tou Refl -> case compSpec @_ @hom to v of
                    Reveal tov Refl -> case compSpec @_ @hom from to of
                        Reveal ft Refl -> case idSpec @_ @hom @a of
                            Reveal idA Refl ->
                                eqSym (idLeftE u)
                                    ~== compCongL idA ft u (eqSym lInv)
                                    ~== compAssocE from to u
                                    ~== compCongR from tou tov eq
                                    ~== eqSym (compAssocE from to v)
                                    ~== compCongL ft idA v lInv
                                    ~== idLeftE v
        )

-- | Any morphism out of a terminal object is a monomorphism.
terminalDomainIsMono ::
    forall {obj} {hom :: obj -> obj -> Type} {one :: obj} {x :: obj}.
    (CatObj hom x) =>
    Terminal hom one ->
    foreach (t :: hom one x) ->
    IsMono hom one x t
terminalDomainIsMono (MkTerminal term) _ =
    MkIsMono
        ( \ @z f g _ -> case term @z of
            MkTerminalMor _ uniq -> uniq f ~== eqSym (uniq g)
        )

-- | Every equalizer morphism is a monomorphism.
equalizerIsMono ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}
           {e :: obj} {eqM :: hom e a}.
    foreach (f :: hom a b) ->
    foreach (g :: hom a b) ->
    Equalizer hom a b f g e eqM ->
    IsMono hom e a eqM
equalizerIsMono f g (MkEqualizer (Reveal meq Refl) sqEq univ) =
    MkIsMono
        ( \ @z u v eqUV ->
            case compSpec @_ @hom meq v of
                Reveal ev Refl -> case compSpec @_ @hom f meq of
                    Reveal fe Refl -> case compSpec @_ @hom g meq of
                        Reveal ge Refl ->
                            case univ @z ev (eqSym (compAssocE f meq v) ~== compCongL fe ge v sqEq ~== compAssocE g meq v) of
                                MkEqualizerMediator _ _ uniq ->
                                    uniq u eqUV ~== eqSym (uniq v eqRefl)
        )

-- | Pulling back a monomorphism along any morphism yields a monomorphism.
pullbackPreservesMono ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {p :: obj} {p1 :: hom p a} {p2 :: hom p b}.
    foreach (f :: hom a c) ->
    foreach (g :: hom b c) ->
    Pullback hom a b c f g p p1 p2 ->
    IsMono hom b c g ->
    IsMono hom p a p1
pullbackPreservesMono f g pb@(MkPullback (Reveal mp1 Refl) (Reveal mp2 Refl) sq _) (MkIsMono monoG) =
    MkIsMono
        ( \ @z u v eqP1 ->
            case compSpec @_ @hom mp1 u of
                Reveal p1u Refl -> case compSpec @_ @hom mp1 v of
                    Reveal p1v Refl -> case compSpec @_ @hom mp2 u of
                        Reveal p2u Refl -> case compSpec @_ @hom mp2 v of
                            Reveal p2v Refl -> case compSpec @_ @hom f mp1 of
                                Reveal fp1 Refl -> case compSpec @_ @hom g mp2 of
                                    Reveal gp2 Refl ->
                                        let eqGP2 :: EqMor hom z c (CompMor hom z b c g p2u) (CompMor hom z b c g p2v)
                                            eqGP2 =
                                                eqSym (compAssocE g mp2 u)
                                                    ~== compCongL gp2 fp1 u (eqSym sq)
                                                    ~== compAssocE f mp1 u
                                                    ~== compCongR f p1u p1v eqP1
                                                    ~== eqSym (compAssocE f mp1 v)
                                                    ~== compCongL fp1 gp2 v sq
                                                    ~== compAssocE g mp2 v
                                         in pullbackEq f g pb u v eqP1 (monoG p2u p2v eqGP2)
        )

-- | The diagonal morphism @<id, id> : a -> a x a@ of a binary product is a monomorphism.
diagIsMono ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {p :: obj}
           {pi1 :: hom p a} {pi2 :: hom p a}.
    BinProduct hom a a p pi1 pi2 ->
    foreach (delta :: hom a p) ->
    EqMor hom a a (CompMor hom a p a pi1 delta) (IdMor hom a) ->
    IsMono hom a p delta
diagIsMono (MkBinProduct (Reveal mp1 Refl) _ _) delta eq1 =
    MkIsMono
        ( \u v eq ->
            case compSpec @_ @hom delta u of
                Reveal du Refl -> case compSpec @_ @hom delta v of
                    Reveal dv Refl -> case compSpec @_ @hom mp1 delta of
                        Reveal p1d Refl -> case idSpec @_ @hom @a of
                            Reveal idA Refl ->
                                eqSym (idLeftE u)
                                    ~== compCongL idA p1d u (eqSym eq1)
                                    ~== compAssocE mp1 delta u
                                    ~== compCongR mp1 du dv eq
                                    ~== eqSym (compAssocE mp1 delta v)
                                    ~== compCongL p1d idA v eq1
                                    ~== idLeftE v
        )

-- ---------------------------------------------------------------------------
-- Finite limits and derived pullbacks
-- ---------------------------------------------------------------------------

-- | Existential package of a terminal object in @hom@.
data SomeTerminal (hom :: obj -> obj -> Type) where
    -- | Package a terminal object @t@.
    MkSomeTerminal ::
        forall {obj} {hom :: obj -> obj -> Type} (t :: obj).
        Terminal hom t ->
        SomeTerminal hom

-- | Existential package of a binary product of @a@ and @b@ in @hom@.
data SomeBinProduct (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) where
    -- | Package a binary product @(p, pi1, pi2)@ of @a@ and @b@.
    MkSomeBinProduct ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}
               (p :: obj) (pi1 :: hom p a) (pi2 :: hom p b).
        BinProduct hom a b p pi1 pi2 ->
        SomeBinProduct hom a b

-- | Existential package of an equalizer of parallel morphisms @f, g :: hom a b@.
data SomeEqualizer (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) (f :: hom a b) (g :: hom a b) where
    -- | Package an equalizer @(e, eqM)@ of @f@ and @g@.
    MkSomeEqualizer ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}
               {f :: hom a b} {g :: hom a b} (e :: obj) (eqM :: hom e a).
        Equalizer hom a b f g e eqM ->
        SomeEqualizer hom a b f g

-- | Existential package of a pullback of cospan @a --f--> c <--g-- b@.
data SomePullback (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) (c :: obj) (f :: hom a c) (g :: hom b c) where
    -- | Package a pullback @(p, p1, p2)@ of @f@ and @g@.
    MkSomePullback ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
               {f :: hom a c} {g :: hom b c} (p :: obj) (p1 :: hom p a) (p2 :: hom p b).
        Pullback hom a b c f g p p1 p2 ->
        SomePullback hom a b c f g

-- | Witness that category @hom@ has all finite limits (terminal object, binary products, and equalizers).
data HasFiniteLimits (hom :: obj -> obj -> Type) where
    -- | Construct finite limits from a terminal object, binary products, and equalizers.
    MkHasFiniteLimits ::
        forall {obj} {hom :: obj -> obj -> Type}.
        (GenCat hom) =>
        SomeTerminal hom ->
        (forall (a :: obj) (b :: obj). (CatObj hom a, CatObj hom b) => SomeBinProduct hom a b) ->
        ( forall (a :: obj) (b :: obj).
          (CatObj hom a, CatObj hom b) =>
          foreach (f :: hom a b) ->
          foreach (g :: hom a b) ->
          SomeEqualizer hom a b f g
        ) ->
        HasFiniteLimits hom

pbFromProdEqSquare ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {prodAB :: obj} {e :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom prodAB, CatObj hom e) =>
    foreach (f :: hom a c) ->
    foreach (g :: hom b c) ->
    foreach (pi1 :: hom prodAB a) ->
    foreach (pi2 :: hom prodAB b) ->
    foreach (eqM :: hom e prodAB) ->
    EqMor hom e c (CompMor hom e prodAB c (CompMor hom prodAB a c f pi1) eqM) (CompMor hom e prodAB c (CompMor hom prodAB b c g pi2) eqM) ->
    EqMor hom e c (CompMor hom e a c f (CompMor hom e prodAB a pi1 eqM)) (CompMor hom e b c g (CompMor hom e prodAB b pi2 eqM))
pbFromProdEqSquare f g pi1 pi2 eqM sqEq =
    eqSym (compAssocE f pi1 eqM) ~== sqEq ~== compAssocE g pi2 eqM

pbFromProdEqMed ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {prodAB :: obj} {e :: obj} {x :: obj}
           {pi1 :: hom prodAB a} {pi2 :: hom prodAB b} {eqM :: hom e prodAB}.
    (CatObj hom x) =>
    foreach (f :: hom a c) ->
    foreach (g :: hom b c) ->
    BinProduct hom a b prodAB pi1 pi2 ->
    Equalizer hom prodAB c (CompMor hom prodAB a c f pi1) (CompMor hom prodAB b c g pi2) e eqM ->
    foreach (h1 :: hom x a) ->
    foreach (h2 :: hom x b) ->
    EqMor hom x c (CompMor hom x a c f h1) (CompMor hom x b c g h2) ->
    PullbackMediator hom a b e (CompMor hom e prodAB a pi1 eqM) (CompMor hom e prodAB b pi2 eqM) x h1 h2
pbFromProdEqMed f g prod@(MkBinProduct (Reveal mp1 Refl) (Reveal mp2 Refl) prodUniv) (MkEqualizer (Reveal meq Refl) _ eqUniv) h1 h2 coneEq =
    case prodUniv @x h1 h2 of
        MkProductMediator (Reveal pairH Refl) eqPH1 eqPH2 _ ->
            case compSpec @_ @hom mp1 pairH of
                Reveal p1p Refl -> case compSpec @_ @hom mp2 pairH of
                    Reveal p2p Refl ->
                        let eqCone :: EqMor hom x c (CompMor hom x prodAB c (CompMor hom prodAB a c f mp1) pairH) (CompMor hom x prodAB c (CompMor hom prodAB b c g mp2) pairH)
                            eqCone =
                                compAssocE f mp1 pairH
                                    ~== compCongR f p1p h1 eqPH1
                                    ~== coneEq
                                    ~== eqSym (compCongR g p2p h2 eqPH2)
                                    ~== eqSym (compAssocE g mp2 pairH)
                         in case eqUniv @x pairH eqCone of
                                MkEqualizerMediator (Reveal u Refl) eqU uniqEq ->
                                    case compSpec @_ @hom meq u of
                                        Reveal eu Refl ->
                                            MkPullbackMediator
                                                (Reveal u Refl)
                                                (compAssocE mp1 meq u ~== compCongR mp1 eu pairH eqU ~== eqPH1)
                                                (compAssocE mp2 meq u ~== compCongR mp2 eu pairH eqU ~== eqPH2)
                                                ( \v eqV1 eqV2 ->
                                                    case compSpec @_ @hom meq v of
                                                        Reveal ev Refl ->
                                                            uniqEq
                                                                v
                                                                ( productEq
                                                                    prod
                                                                    ev
                                                                    pairH
                                                                    (eqSym (compAssocE mp1 meq v) ~== eqV1 ~== eqSym eqPH1)
                                                                    (eqSym (compAssocE mp2 meq v) ~== eqV2 ~== eqSym eqPH2)
                                                                )
                                                )

-- | Any category with finite limits (binary products and equalizers) has all pullbacks.
finiteLimitsGivePullbacks ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}.
    (CatObj hom a, CatObj hom b, CatObj hom c) =>
    HasFiniteLimits hom ->
    foreach (f :: hom a c) ->
    foreach (g :: hom b c) ->
    SomePullback hom a b c f g
finiteLimitsGivePullbacks (MkHasFiniteLimits _ mkProd mkEq) f g =
    case mkProd @a @b of
        MkSomeBinProduct prod@(MkBinProduct (Reveal mp1 Refl) (Reveal mp2 Refl) _) ->
            case compSpec @_ @hom f mp1 of
                Reveal f1 Refl -> case compSpec @_ @hom g mp2 of
                    Reveal g2 Refl -> case mkEq f1 g2 of
                        MkSomeEqualizer eq@(MkEqualizer (Reveal meq Refl) sqEq _) ->
                            case compSpec @_ @hom mp1 meq of
                                Reveal p1 Refl -> case compSpec @_ @hom mp2 meq of
                                    Reveal p2 Refl ->
                                        MkSomePullback
                                            ( MkPullback
                                                (Reveal p1 Refl)
                                                (Reveal p2 Refl)
                                                (pbFromProdEqSquare f g mp1 mp2 meq sqEq)
                                                (\ @_ h1 h2 coneEq -> pbFromProdEqMed f g prod eq h1 h2 coneEq)
                                            )

-- | 'SetoidHom' has all finite limits (via 'setoidTerminal', 'setoidProduct', and 'setoidEqualizer').
setoidHasFiniteLimits :: HasFiniteLimits SetoidHom
setoidHasFiniteLimits =
    MkHasFiniteLimits
        (MkSomeTerminal setoidTerminal)
        (\ @a @b -> case setoidProduct @a @b of MkBinProductAt p -> MkSomeBinProduct p)
        (\f g -> case setoidEqualizer f g of MkEqualizerAt e -> MkSomeEqualizer e)

-- ---------------------------------------------------------------------------
-- Exponentials and Cartesian closed categories
-- ---------------------------------------------------------------------------

-- | Universal currying witness @lam : x -> b^a@ for @h : x x a -> b@.
data ExpMediator
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (expObj :: obj)
    (p :: obj)
    (pi1 :: hom p expObj)
    (pi2 :: hom p a)
    (evalM :: hom p b)
    (x :: obj)
    (q :: obj)
    (q1 :: hom q x)
    (q2 :: hom q a)
    (h :: hom q b)
    where
    -- | Construct a curried mediator @lam@ together with @lam x id_a@, beta law, and eta uniqueness.
    MkExpMediator ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {expObj :: obj}
               {p :: obj} {pi1 :: hom p expObj} {pi2 :: hom p a} {evalM :: hom p b}
               {x :: obj} {q :: obj} {q1 :: hom q x} {q2 :: hom q a} {h :: hom q b}
               (lam :: hom x expObj) (lamProd :: hom q p).
        Inspect lam ->
        Inspect lamProd ->
        EqMor hom q expObj (CompMor hom q p expObj pi1 lamProd) (CompMor hom q x expObj lam q1) ->
        EqMor hom q a (CompMor hom q p a pi2 lamProd) q2 ->
        EqMor hom q b (CompMor hom q p b evalM lamProd) h ->
        ( foreach (v :: hom x expObj) ->
          foreach (vProd :: hom q p) ->
          EqMor hom q expObj (CompMor hom q p expObj pi1 vProd) (CompMor hom q x expObj v q1) ->
          EqMor hom q a (CompMor hom q p a pi2 vProd) q2 ->
          EqMor hom q b (CompMor hom q p b evalM vProd) h ->
          EqMor hom x expObj v lam
        ) ->
        ExpMediator hom a b expObj p pi1 pi2 evalM x q q1 q2 h

-- | Exponential object @(expObj, evalM)@ representing @b^a@ with product @expObj x a@.
data Exponential
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (expObj :: obj)
    (p :: obj)
    (pi1 :: hom p expObj)
    (pi2 :: hom p a)
    (evalM :: hom p b)
    where
    -- | Package an exponential object @expObj@, its product @expObj x a@, evaluation @evalM@, and currying universal property.
    MkExponential ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {expObj :: obj}
               {p :: obj} {pi1 :: hom p expObj} {pi2 :: hom p a} {evalM :: hom p b}.
        (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom expObj, CatObj hom p) =>
        BinProduct hom expObj a p pi1 pi2 ->
        Inspect evalM ->
        ( forall (x :: obj) (q :: obj) (q1 :: hom q x) (q2 :: hom q a).
          BinProduct hom x a q q1 q2 ->
          foreach (h :: hom q b) ->
          ExpMediator hom a b expObj p pi1 pi2 evalM x q q1 q2 h
        ) ->
        Exponential hom a b expObj p pi1 pi2 evalM

-- | Existential package of an exponential @b^a@ in @hom@.
data SomeExponential (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) where
    -- | Package an exponential @(expObj, p, pi1, pi2, evalM)@ of @b@ by @a@.
    MkSomeExponential ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}
               (expObj :: obj) (p :: obj) (pi1 :: hom p expObj) (pi2 :: hom p a) (evalM :: hom p b).
        Exponential hom a b expObj p pi1 pi2 evalM ->
        SomeExponential hom a b

expRoundTrip ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}
           {e1 :: obj} {p1 :: obj} {pi11 :: hom p1 e1} {pi12 :: hom p1 a} {ev1 :: hom p1 b}
           {e2 :: obj} {p2 :: obj}.
    (CatObj hom e2, CatObj hom p2) =>
    Exponential hom a b e1 p1 pi11 pi12 ev1 ->
    foreach (mp21 :: hom p2 e2) ->
    foreach (mp22 :: hom p2 a) ->
    foreach (mev2 :: hom p2 b) ->
    foreach (to :: hom e1 e2) ->
    foreach (toP :: hom p1 p2) ->
    foreach (from :: hom e2 e1) ->
    foreach (fromP :: hom p2 p1) ->
    EqMor hom p1 e2 (CompMor hom p1 p2 e2 mp21 toP) (CompMor hom p1 e1 e2 to pi11) ->
    EqMor hom p1 a (CompMor hom p1 p2 a mp22 toP) pi12 ->
    EqMor hom p1 b (CompMor hom p1 p2 b mev2 toP) ev1 ->
    EqMor hom p2 e1 (CompMor hom p2 p1 e1 pi11 fromP) (CompMor hom p2 e2 e1 from mp21) ->
    EqMor hom p2 a (CompMor hom p2 p1 a pi12 fromP) mp22 ->
    EqMor hom p2 b (CompMor hom p2 p1 b ev1 fromP) mev2 ->
    EqMor hom e1 e1 (CompMor hom e1 e2 e1 from to) (IdMor hom e1)
expRoundTrip (MkExponential prod1@(MkBinProduct (Reveal mp11 Refl) (Reveal mp12 Refl) _) (Reveal mev1 Refl) univ1) mp21 mp22 mev2 to toP from fromP to1 to2 toBeta from1 from2 fromBeta =
    case univ1 prod1 mev1 of
        MkExpMediator _ _ _ _ _ uniq1 ->
            case idSpec @_ @hom @e1 of
                Reveal idE1 Refl -> case idSpec @_ @hom @p1 of
                    Reveal idP1 Refl -> case compSpec @_ @hom from to of
                        Reveal ft Refl -> case compSpec @_ @hom fromP toP of
                            Reveal ftP Refl -> case compSpec @_ @hom mp11 fromP of
                                Reveal p11fP Refl -> case compSpec @_ @hom from mp21 of
                                    Reveal fp21 Refl -> case compSpec @_ @hom mp21 toP of
                                        Reveal p21tP Refl -> case compSpec @_ @hom to mp11 of
                                            Reveal t11 Refl ->
                                                let eq1 :: EqMor hom p1 e1 (CompMor hom p1 p1 e1 mp11 ftP) (CompMor hom p1 e1 e1 ft mp11)
                                                    eq1 =
                                                        eqSym (compAssocE mp11 fromP toP)
                                                            ~== compCongL p11fP fp21 toP from1
                                                            ~== compAssocE from mp21 toP
                                                            ~== compCongR from p21tP t11 to1
                                                            ~== eqSym (compAssocE from to mp11)
                                                    eq2 :: EqMor hom p1 a (CompMor hom p1 p1 a mp12 ftP) mp12
                                                    eq2 = compStepL mp12 fromP toP mp22 mp12 from2 to2
                                                    eqBeta :: EqMor hom p1 b (CompMor hom p1 p1 b mev1 ftP) mev1
                                                    eqBeta = compStepL mev1 fromP toP mev2 mev1 fromBeta toBeta
                                                 in uniq1 ft ftP eq1 eq2 eqBeta
                                                        ~== eqSym (uniq1 idE1 idP1 (idRightE mp11 ~== eqSym (idLeftE mp11)) (idRightE mp12) (idRightE mev1))

-- | Any two exponentials of @b@ by @a@ are uniquely isomorphic.
exponentialUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}
           {e1 :: obj} {p1 :: obj} {pi11 :: hom p1 e1} {pi12 :: hom p1 a} {ev1 :: hom p1 b}
           {e2 :: obj} {p2 :: obj} {pi21 :: hom p2 e2} {pi22 :: hom p2 a} {ev2 :: hom p2 b}.
    Exponential hom a b e1 p1 pi11 pi12 ev1 ->
    Exponential hom a b e2 p2 pi21 pi22 ev2 ->
    GenCatIso hom e1 e2
exponentialUnique exp1@(MkExponential prod1@(MkBinProduct (Reveal mp11 Refl) (Reveal mp12 Refl) _) (Reveal mev1 Refl) univ1) exp2@(MkExponential prod2@(MkBinProduct (Reveal mp21 Refl) (Reveal mp22 Refl) _) (Reveal mev2 Refl) univ2) =
    case univ2 prod1 mev1 of
        MkExpMediator (Reveal to Refl) (Reveal toP Refl) to1 to2 toBeta _ ->
            case univ1 prod2 mev2 of
                MkExpMediator (Reveal from Refl) (Reveal fromP Refl) from1 from2 fromBeta _ ->
                    MkGenCatIso
                        ( Pair
                            to
                            ( Pair
                                from
                                ( MkIsGenCatIso
                                    (expRoundTrip exp1 mp21 mp22 mev2 to toP from fromP to1 to2 toBeta from1 from2 fromBeta)
                                    (expRoundTrip exp2 mp11 mp12 mev1 from fromP to toP from1 from2 fromBeta to1 to2 toBeta)
                                )
                            )
                        )

-- | A Cartesian closed category (terminal object, all binary products, and all exponentials).
data CCC (hom :: obj -> obj -> Type) where
    -- | Construct a Cartesian closed category from terminal object, binary products, and exponentials.
    MkCCC ::
        forall {obj} {hom :: obj -> obj -> Type}.
        (GenCat hom) =>
        SomeTerminal hom ->
        (forall (a :: obj) (b :: obj). (CatObj hom a, CatObj hom b) => SomeBinProduct hom a b) ->
        (forall (a :: obj) (b :: obj). (CatObj hom a, CatObj hom b) => SomeExponential hom a b) ->
        CCC hom

-- | Elements of the exponential setoid @ExpObjSetoid a b@ representing @b^a@ in 'SetoidHom'.
data ExpElem (a :: Type) (b :: Type) where
    -- | Direct setoid homomorphism @f :: SetoidHom a b@.
    MkExpHom ::
        forall {a :: Type} {b :: Type} {f :: SetoidHom a b}.
        Inspect f ->
        ExpElem a b
    -- | Curried application of @h :: SetoidHom (ProdSetoid x a) b@ at @z :: SCarrier x@.
    MkExpCurry ::
        forall {a :: Type} {b :: Type} {x :: Type} {h :: SetoidHom (ProdSetoid x a) b}.
        Inspect h ->
        SCarrier x ->
        ExpElem a b

-- | Evaluate an 'ExpElem' at an argument @y :: SCarrier a@ at the type level.
type EvalExpElem :: forall {a :: Type} {b :: Type}. ExpElem a b -> SCarrier a -> SCarrier b
type family EvalExpElem e y where
    EvalExpElem (MkExpHom (_ :: Inspect f)) y = ApplySH f y
    EvalExpElem (MkExpCurry (_ :: Inspect h) z) y = ApplySH h '(z, y)

evalExpElemSpec ::
    forall {a :: Type} {b :: Type}.
    (IsSetoid a, IsSetoid b) =>
    foreach (e :: ExpElem a b) ->
    foreach (y :: SCarrier a) ->
    Inspect (EvalExpElem e y)
evalExpElemSpec (MkExpHom (Reveal f Refl)) y = applySHSpec f y
evalExpElemSpec (MkExpCurry (Reveal h Refl) z) y =
    case setoidDomObj (Dict :: Dict (IsSetoid b)) h of
        Dict -> applySHSpec h (z, y)

pairEqSnd ::
    forall {x :: Type} {a :: Type} {z :: SCarrier x} {y1 :: SCarrier a} {y2 :: SCarrier a}.
    (IsSetoid (ProdSetoid x a)) =>
    EqS a y1 y2 ->
    EqS (ProdSetoid x a) '(z, y1) '(z, y2)
pairEqSnd eqY =
    case sExtraDict @(ProdSetoid x a) of
        Dict -> MkEqS (MkProdSetoidEq (sRefl @x) eqY)

evalExpElemRespectsArg ::
    forall {a :: Type} {b :: Type}.
    (IsSetoid a, IsSetoid b) =>
    foreach (e :: ExpElem a b) ->
    foreach (y1 :: SCarrier a) ->
    foreach (y2 :: SCarrier a) ->
    EqS a y1 y2 ->
    EqS b (EvalExpElem e y1) (EvalExpElem e y2)
evalExpElemRespectsArg (MkExpHom rf) =
    \y1 y2 eqY -> case rf of
        Reveal f Refl -> respectsSH f y1 y2 eqY
evalExpElemRespectsArg (MkExpCurry rh z) =
    \y1 y2 eqY -> case rh of
        Reveal h Refl ->
            case setoidDomObj (Dict :: Dict (IsSetoid b)) h of
                Dict -> respectsSH h (z, y1) (z, y2) (pairEqSnd eqY)

-- | Pointwise equivalence on 'ExpElem a b'.
type ExpElemEq :: forall (a :: Type) -> forall (b :: Type) -> ExpElem a b -> ExpElem a b -> Type
data ExpElemEq a b e1 e2 where
    -- | Two exponential elements are equivalent when they agree on every @y :: SCarrier a@.
    MkExpElemEq ::
        forall {a :: Type} {b :: Type} {e1 :: ExpElem a b} {e2 :: ExpElem a b}.
        (foreach (y :: SCarrier a) -> EqS b (EvalExpElem e1 y) (EvalExpElem e2 y)) ->
        ExpElemEq a b e1 e2

-- | Exponential setoid @b^a@ in 'SetoidHom'.
data ExpObjSetoid (a :: Type) (b :: Type)

type instance SCarrier (ExpObjSetoid a b) = ExpElem a b
type instance SEq (ExpObjSetoid a b) e1 e2 = ExpElemEq a b e1 e2
type instance SetoidExtra (ExpObjSetoid a b) = (IsSetoid a, IsSetoid b)

instance (IsSetoid a, IsSetoid b) => IsSetoid (ExpObjSetoid a b) where
    sExtraDict = Dict
    sRefl = MkEqS (MkExpElemEq (\_ -> sRefl @b))
    sSym (MkEqS (MkExpElemEq eq)) = MkEqS (MkExpElemEq (\y -> sSym @b (eq y)))
    sTrans (MkEqS (MkExpElemEq eq1)) (MkEqS (MkExpElemEq eq2)) =
        MkEqS (MkExpElemEq (\y -> sTrans @b (eq1 y) (eq2 y)))

-- Local transparent product operations so ApplySH reduces definitionally to FstP / SndP.
data ToposFstTag
data ToposSndTag
data ToposFanTag (x :: Type) (a :: Type) (b :: Type) (h1 :: SetoidHom x a) (h2 :: SetoidHom x b)

type instance ApplySetoidTag ToposFstTag (ProdSetoid a b) a p = FstP p
type instance ApplySetoidTag ToposSndTag (ProdSetoid a b) b p = SndP p
type instance ApplySetoidTag (ToposFanTag x a b h1 h2) x (ProdSetoid a b) z = '(ApplySH h1 z, ApplySH h2 z)

toposFstEval :: forall {a :: Type} {b :: Type}. foreach (p :: (a, b)) -> Inspect (FstP p)
toposFstEval (x, _) = Reveal x Refl

toposSndEval :: forall {a :: Type} {b :: Type}. foreach (p :: (a, b)) -> Inspect (SndP p)
toposSndEval (_, y) = Reveal y Refl

toposRevealPair :: forall {a :: Type} {b :: Type}. foreach (x :: a) -> foreach (y :: b) -> Inspect '(x, y)
toposRevealPair x y = Reveal (x, y) Refl

toposFstOp :: forall (a :: Type) (b :: Type). (IsSetoid a, IsSetoid b) => SetoidOp ToposFstTag (ProdSetoid a b) a
toposFstOp = MkSetoidOp toposFstEval (\_ _ (MkEqS (MkProdSetoidEq ex _)) -> ex)

toposSndOp :: forall (a :: Type) (b :: Type). (IsSetoid a, IsSetoid b) => SetoidOp ToposSndTag (ProdSetoid a b) b
toposSndOp = MkSetoidOp toposSndEval (\_ _ (MkEqS (MkProdSetoidEq _ ey)) -> ey)

toposFanOp ::
    forall (x :: Type) (a :: Type) (b :: Type).
    (IsSetoid x, IsSetoid a, IsSetoid b) =>
    foreach (h1 :: SetoidHom x a) ->
    foreach (h2 :: SetoidHom x b) ->
    SetoidOp (ToposFanTag x a b h1 h2) x (ProdSetoid a b)
toposFanOp h1 h2 =
    MkSetoidOp
        ( \z -> case applySHSpec h1 z of
            Reveal x1 Refl -> case applySHSpec h2 z of
                Reveal x2 Refl -> toposRevealPair x1 x2
        )
        (\z1 z2 eqZ -> MkEqS (MkProdSetoidEq (respectsSH h1 z1 z2 eqZ) (respectsSH h2 z1 z2 eqZ)))

data PairView (u :: Type) (v :: Type) (p :: (u, v)) where
    MkPairView ::
        forall {u :: Type} {v :: Type} {p :: (u, v)} (x :: u) (y :: v).
        Inspect x ->
        Inspect y ->
        (p :~: '(x, y)) ->
        (FstP p :~: x) ->
        (SndP p :~: y) ->
        PairView u v p

pairView ::
    forall {u :: Type} {v :: Type}.
    foreach (p :: (u, v)) ->
    PairView u v p
pairView (x, y) = MkPairView (Reveal x Refl) (Reveal y Refl) Refl Refl Refl

mkTransparentProd ::
    forall (a :: Type) (b :: Type)
           (fOp :: SetoidOp ToposFstTag (ProdSetoid a b) a)
           (sOp :: SetoidOp ToposSndTag (ProdSetoid a b) b).
    (IsSetoid a, IsSetoid b) =>
    foreach (p1 :: SetoidHom (ProdSetoid a b) a) ->
    (p1 :~: SetoidBase fOp) ->
    foreach (p2 :: SetoidHom (ProdSetoid a b) b) ->
    (p2 :~: SetoidBase sOp) ->
    BinProduct SetoidHom a b (ProdSetoid a b) p1 p2
mkTransparentProd p1 Refl p2 Refl =
    MkBinProduct
        (Reveal p1 Refl)
        (Reveal p2 Refl)
        ( \ @x h1 h2 ->
            withSetoidOp
                (toposFanOp @x @a @b h1 h2)
                ( \u Refl ->
                    MkProductMediator
                        (Reveal u Refl)
                        (MkEqMor (MkSetoidHomEq (\_ -> sRefl @a)))
                        (MkEqMor (MkSetoidHomEq (\_ -> sRefl @b)))
                        ( \_ (MkEqMor (MkSetoidHomEq ev1)) (MkEqMor (MkSetoidHomEq ev2)) ->
                            MkEqMor (MkSetoidHomEq (\z -> MkEqS (MkProdSetoidEq (ev1 z) (ev2 z))))
                        )
                )
        )

data ExpEvalTag (a :: Type) (b :: Type)

type instance
    ApplySetoidTag (ExpEvalTag a b) (ProdSetoid (ExpObjSetoid a b) a) b p =
        EvalExpElem (FstP p) (SndP p)

expEvalSpec ::
    forall {a :: Type} {b :: Type}.
    (IsSetoid a, IsSetoid b) =>
    foreach (p :: (ExpElem a b, SCarrier a)) ->
    Inspect (EvalExpElem (FstP p) (SndP p))
expEvalSpec (e, y) = evalExpElemSpec e y

expEvalRespects ::
    forall {a :: Type} {b :: Type}.
    (IsSetoid a, IsSetoid b) =>
    foreach (p1 :: (ExpElem a b, SCarrier a)) ->
    foreach (p2 :: (ExpElem a b, SCarrier a)) ->
    EqS (ProdSetoid (ExpObjSetoid a b) a) p1 p2 ->
    EqS b (EvalExpElem (FstP p1) (SndP p1)) (EvalExpElem (FstP p2) (SndP p2))
expEvalRespects p1 p2 eqP =
    case pairView p1 of
        MkPairView _ (Reveal y1 Refl) Refl Refl Refl ->
            case pairView p2 of
                MkPairView (Reveal e2 Refl) (Reveal y2 Refl) Refl Refl Refl ->
                    case eqP of
                        MkEqS (MkProdSetoidEq (MkEqS (MkExpElemEq eqE)) eqY) ->
                            eqE y1 ~==~ evalExpElemRespectsArg e2 y1 y2 eqY

expEvalOp ::
    forall (a :: Type) (b :: Type).
    (IsSetoid a, IsSetoid b) =>
    SetoidOp (ExpEvalTag a b) (ProdSetoid (ExpObjSetoid a b) a) b
expEvalOp = MkSetoidOp expEvalSpec expEvalRespects

data ExpCurryTag
    (a :: Type)
    (b :: Type)
    (x :: Type)
    (h :: SetoidHom (ProdSetoid x a) b)
    (ih :: Inspect h)

type instance
    ApplySetoidTag (ExpCurryTag a b x h ih) x (ExpObjSetoid a b) z =
        MkExpCurry ih z

revealExpCurry ::
    forall {a :: Type} {b :: Type} {x :: Type} {h :: SetoidHom (ProdSetoid x a) b}.
    foreach (ih :: Inspect h) ->
    foreach (z :: SCarrier x) ->
    Inspect (MkExpCurry ih z)
revealExpCurry ih z = Reveal (MkExpCurry ih z) Refl

expCurryOp ::
    forall (a :: Type) (b :: Type) (x :: Type).
    (IsSetoid a, IsSetoid b, IsSetoid x) =>
    foreach (h :: SetoidHom (ProdSetoid x a) b) ->
    foreach (ih :: Inspect h) ->
    SetoidOp (ExpCurryTag a b x h ih) x (ExpObjSetoid a b)
expCurryOp h ih =
    MkSetoidOp
        (revealExpCurry ih)
        (\z1 z2 eqZ -> MkEqS (MkExpElemEq (\y -> respectsSH h (z1, y) (z2, y) (MkEqS (MkProdSetoidEq eqZ (sRefl @a))))))

setoidExpBeta ::
    forall {a :: Type} {b :: Type} {x :: Type} {q :: Type}
           {evOp :: SetoidOp (ExpEvalTag a b) (ProdSetoid (ExpObjSetoid a b) a) b}
           {fOp :: SetoidOp ToposFstTag (ProdSetoid (ExpObjSetoid a b) a) (ExpObjSetoid a b)}
           {sOp :: SetoidOp ToposSndTag (ProdSetoid (ExpObjSetoid a b) a) a}
           {h :: SetoidHom q b} {toQ :: SetoidHom (ProdSetoid x a) q} {ih :: Inspect (SetoidComp h toQ)}
           {lamOp :: SetoidOp (ExpCurryTag a b x (SetoidComp h toQ) ih) x (ExpObjSetoid a b)}.
    (IsSetoid a, IsSetoid b, IsSetoid x, IsSetoid q) =>
    foreach (mq1 :: SetoidHom q x) ->
    foreach (mq2 :: SetoidHom q a) ->
    foreach (toQM :: SetoidHom (ProdSetoid x a) q) ->
    (toQM :~: toQ) ->
    foreach (hM :: SetoidHom q b) ->
    (hM :~: h) ->
    foreach (lamProd :: SetoidHom q (ProdSetoid (ExpObjSetoid a b) a)) ->
    EqMor SetoidHom q (ExpObjSetoid a b) (SetoidComp (SetoidBase fOp) lamProd) (SetoidComp (SetoidBase lamOp) mq1) ->
    EqMor SetoidHom q a (SetoidComp (SetoidBase sOp) lamProd) mq2 ->
    (foreach (w :: SCarrier q) -> EqS q (ApplySH toQM '(ApplySH mq1 w, ApplySH mq2 w)) w) ->
    EqMor SetoidHom q b (SetoidComp (SetoidBase evOp) lamProd) hM
setoidExpBetaAt ::
    forall {a :: Type} {b :: Type} {x :: Type} {q :: Type}.
    (IsSetoid a, IsSetoid b, IsSetoid x, IsSetoid q) =>
    foreach (toQM :: SetoidHom (ProdSetoid x a) q) ->
    foreach (hM :: SetoidHom q b) ->
    foreach (xW :: SCarrier x) ->
    foreach (yW :: SCarrier a) ->
    foreach (aW :: SCarrier a) ->
    foreach (w :: SCarrier q) ->
    EqS a yW aW ->
    EqS q (ApplySH toQM '(xW, aW)) w ->
    EqS b (ApplySH hM (ApplySH toQM '(xW, yW))) (ApplySH hM w)
setoidExpBetaAt toQM hM xW yW aW w eqYA eqRound =
    case toposRevealPair xW aW of
        Reveal xaW Refl -> case toposRevealPair xW yW of
            Reveal xyW Refl -> case applySHSpec toQM xaW of
                Reveal toQXA Refl -> case applySHSpec toQM xyW of
                    Reveal toQXY Refl ->
                        respectsSH hM toQXY toQXA (respectsSH toQM xyW xaW (MkEqS (MkProdSetoidEq (sRefl @x) eqYA)))
                            ~==~ respectsSH hM toQXA w eqRound

setoidExpBeta mq1 mq2 toQM Refl hM Refl lamProd (MkEqMor (MkSetoidHomEq eqLP1)) (MkEqMor (MkSetoidHomEq eqLP2)) eqRound =
    MkEqMor
        ( MkSetoidHomEq
            ( \w ->
                case applySHSpec lamProd w of
                    Reveal pW Refl -> case pairView pW of
                        MkPairView _ (Reveal yW Refl) Refl Refl Refl ->
                            case applySHSpec mq1 w of
                                Reveal xW Refl -> case applySHSpec mq2 w of
                                    Reveal aW Refl ->
                                        case eqLP1 w of
                                            MkEqS (MkExpElemEq eqE) ->
                                                eqE yW ~==~ setoidExpBetaAt toQM hM xW yW aW w (eqLP2 w) (eqRound w)
            )
        )

setoidExpEta ::
    forall {a :: Type} {b :: Type} {x :: Type} {q :: Type}
           {evOp :: SetoidOp (ExpEvalTag a b) (ProdSetoid (ExpObjSetoid a b) a) b}
           {fOp :: SetoidOp ToposFstTag (ProdSetoid (ExpObjSetoid a b) a) (ExpObjSetoid a b)}
           {sOp :: SetoidOp ToposSndTag (ProdSetoid (ExpObjSetoid a b) a) a}
           {xfOp :: SetoidOp ToposFstTag (ProdSetoid x a) x}
           {xsOp :: SetoidOp ToposSndTag (ProdSetoid x a) a}
           {h :: SetoidHom q b} {toQ :: SetoidHom (ProdSetoid x a) q} {ih :: Inspect (SetoidComp h toQ)}
           {lamOp :: SetoidOp (ExpCurryTag a b x (SetoidComp h toQ) ih) x (ExpObjSetoid a b)}.
    (IsSetoid a, IsSetoid b, IsSetoid x, IsSetoid q) =>
    foreach (mq1 :: SetoidHom q x) ->
    foreach (mq2 :: SetoidHom q a) ->
    foreach (toQM :: SetoidHom (ProdSetoid x a) q) ->
    (toQM :~: toQ) ->
    foreach (hM :: SetoidHom q b) ->
    (hM :~: h) ->
    foreach (v :: SetoidHom x (ExpObjSetoid a b)) ->
    foreach (vProd :: SetoidHom q (ProdSetoid (ExpObjSetoid a b) a)) ->
    EqMor SetoidHom (ProdSetoid x a) x (SetoidComp mq1 toQM) (SetoidBase xfOp) ->
    EqMor SetoidHom (ProdSetoid x a) a (SetoidComp mq2 toQM) (SetoidBase xsOp) ->
    EqMor SetoidHom q (ExpObjSetoid a b) (SetoidComp (SetoidBase fOp) vProd) (SetoidComp v mq1) ->
    EqMor SetoidHom q a (SetoidComp (SetoidBase sOp) vProd) mq2 ->
    EqMor SetoidHom q b (SetoidComp (SetoidBase evOp) vProd) hM ->
    EqMor SetoidHom x (ExpObjSetoid a b) v (SetoidBase lamOp)
setoidExpEta mq1 mq2 toQM Refl _ Refl v vProd (MkEqMor (MkSetoidHomEq eqTo1)) (MkEqMor (MkSetoidHomEq eqTo2)) (MkEqMor (MkSetoidHomEq eqVP1)) (MkEqMor (MkSetoidHomEq eqVP2)) (MkEqMor (MkSetoidHomEq eqVEv)) =
    MkEqMor
        ( MkSetoidHomEq
            ( \z ->
                MkEqS
                    ( MkExpElemEq
                        ( \y ->
                            case toposRevealPair z y of
                                Reveal zy Refl -> case applySHSpec toQM zy of
                                    Reveal w Refl -> case applySHSpec vProd w of
                                        Reveal pW Refl -> case pairView pW of
                                            MkPairView _ (Reveal yW Refl) Refl Refl Refl ->
                                                case applySHSpec mq1 w of
                                                    Reveal xW Refl -> case applySHSpec mq2 w of
                                                        Reveal aW Refl -> case applySHSpec v xW of
                                                            Reveal vXW Refl ->
                                                                case respectsSH v z xW (sSym @x (eqTo1 zy)) of
                                                                    MkEqS (MkExpElemEq eqVzVx) ->
                                                                        case eqVP1 w of
                                                                            MkEqS (MkExpElemEq eqEwVx) ->
                                                                                eqVzVx y
                                                                                    ~==~ evalExpElemRespectsArg vXW y aW (sSym @a (eqTo2 zy))
                                                                                    ~==~ evalExpElemRespectsArg vXW aW yW (sSym @a (eqVP2 w))
                                                                                    ~==~ sSym @b (eqEwVx yW)
                                                                                    ~==~ eqVEv w
                        )
                    )
            )
        )

setoidExpRunCurry ::
    forall {a :: Type} {b :: Type} {x :: Type} {q :: Type}
           {fOp :: SetoidOp ToposFstTag (ProdSetoid (ExpObjSetoid a b) a) (ExpObjSetoid a b)}
           {sOp :: SetoidOp ToposSndTag (ProdSetoid (ExpObjSetoid a b) a) a}
           {xfOp :: SetoidOp ToposFstTag (ProdSetoid x a) x}
           {xsOp :: SetoidOp ToposSndTag (ProdSetoid x a) a}
           {evOp :: SetoidOp (ExpEvalTag a b) (ProdSetoid (ExpObjSetoid a b) a) b}.
    (IsSetoid a, IsSetoid b, IsSetoid x, IsSetoid q) =>
    ( forall (u :: Type).
      (IsSetoid u) =>
      foreach (f1 :: SetoidHom u (ExpObjSetoid a b)) ->
      foreach (f2 :: SetoidHom u a) ->
      ProductMediator SetoidHom (ExpObjSetoid a b) a (ProdSetoid (ExpObjSetoid a b) a) (SetoidBase fOp) (SetoidBase sOp) u f1 f2
    ) ->
    foreach (mq1 :: SetoidHom q x) ->
    foreach (mq2 :: SetoidHom q a) ->
    foreach (toQ :: SetoidHom (ProdSetoid x a) q) ->
    foreach (h :: SetoidHom q b) ->
    foreach (h' :: SetoidHom (ProdSetoid x a) b) ->
    (h' :~: SetoidComp h toQ) ->
    foreach (ih' :: Inspect h') ->
    EqMor SetoidHom (ProdSetoid x a) x (SetoidComp mq1 toQ) (SetoidBase xfOp) ->
    EqMor SetoidHom (ProdSetoid x a) a (SetoidComp mq2 toQ) (SetoidBase xsOp) ->
    (foreach (w :: SCarrier q) -> EqS q (ApplySH toQ '(ApplySH mq1 w, ApplySH mq2 w)) w) ->
    ExpMediator SetoidHom a b (ExpObjSetoid a b) (ProdSetoid (ExpObjSetoid a b) a) (SetoidBase fOp) (SetoidBase sOp) (SetoidBase evOp) x q mq1 mq2 h
setoidExpRunCurry prodEAUniv mq1 mq2 toQ h h' Refl ih' eqToQ1 eqToQ2 eqRound =
    withSetoidOp
        (expCurryOp @a @b @x h' ih')
        ( \lam Refl ->
            case compSpec @_ @SetoidHom lam mq1 of
                Reveal lamQ1 Refl ->
                    case prodEAUniv @q lamQ1 mq2 of
                        MkProductMediator (Reveal lamProd Refl) eqLP1 eqLP2 _ ->
                            MkExpMediator
                                (Reveal lam Refl)
                                (Reveal lamProd Refl)
                                eqLP1
                                eqLP2
                                (setoidExpBeta mq1 mq2 toQ Refl h Refl lamProd eqLP1 eqLP2 eqRound)
                                ( \v vProd eqVP1 eqVP2 eqVEv ->
                                    setoidExpEta mq1 mq2 toQ Refl h Refl v vProd eqToQ1 eqToQ2 eqVP1 eqVP2 eqVEv
                                )
        )

setoidExpMed ::
    forall {a :: Type} {b :: Type} {x :: Type} {q :: Type}
           {q1 :: SetoidHom q x} {q2 :: SetoidHom q a}
           {fOp :: SetoidOp ToposFstTag (ProdSetoid (ExpObjSetoid a b) a) (ExpObjSetoid a b)}
           {sOp :: SetoidOp ToposSndTag (ProdSetoid (ExpObjSetoid a b) a) a}
           {evOp :: SetoidOp (ExpEvalTag a b) (ProdSetoid (ExpObjSetoid a b) a) b}.
    (IsSetoid a, IsSetoid b) =>
    BinProduct SetoidHom (ExpObjSetoid a b) a (ProdSetoid (ExpObjSetoid a b) a) (SetoidBase fOp) (SetoidBase sOp) ->
    BinProduct SetoidHom x a q q1 q2 ->
    foreach (h :: SetoidHom q b) ->
    ExpMediator SetoidHom a b (ExpObjSetoid a b) (ProdSetoid (ExpObjSetoid a b) a) (SetoidBase fOp) (SetoidBase sOp) (SetoidBase evOp) x q q1 q2 h
setoidExpMed (MkBinProduct _ _ prodEAUniv) prodXA@(MkBinProduct (Reveal mq1 Refl) (Reveal mq2 Refl) prodXAUniv) h =
    withSetoidOp
        (toposFstOp @x @a)
        ( \ @xfOp sfst Refl ->
            withSetoidOp
                (toposSndOp @x @a)
                ( \ @xsOp ssnd Refl ->
                    case mkTransparentProd @x @a @xfOp @xsOp sfst Refl ssnd Refl of
                        MkBinProduct _ _ prodStdUniv ->
                            case prodXAUniv @(ProdSetoid x a) sfst ssnd of
                                MkProductMediator (Reveal toQ Refl) eqToQ1 eqToQ2 _ ->
                                    case prodStdUniv @q mq1 mq2 of
                                        MkProductMediator (Reveal fromQ Refl) eqFromQ1 eqFromQ2 _ ->
                                            case compSpec @_ @SetoidHom toQ fromQ of
                                                Reveal tf Refl ->
                                                    let eqToFrom :: EqMor SetoidHom q q tf SetoidId
                                                        eqToFrom =
                                                            productEq
                                                                prodXA
                                                                tf
                                                                SetoidId
                                                                (compStepL mq1 toQ fromQ sfst mq1 eqToQ1 eqFromQ1 ~== eqSym (idRightE mq1))
                                                                (compStepL mq2 toQ fromQ ssnd mq2 eqToQ2 eqFromQ2 ~== eqSym (idRightE mq2))
                                                     in case eqToFrom of
                                                            MkEqMor (MkSetoidHomEq eqTF) ->
                                                                case eqFromQ1 of
                                                                    MkEqMor (MkSetoidHomEq eqFQ1) ->
                                                                        case eqFromQ2 of
                                                                            MkEqMor (MkSetoidHomEq eqFQ2) ->
                                                                                let eqRound :: foreach (w :: SCarrier q) -> EqS q (ApplySH toQ '(ApplySH mq1 w, ApplySH mq2 w)) w
                                                                                    eqRound w =
                                                                                        case applySHSpec mq1 w of
                                                                                            Reveal xW Refl -> case applySHSpec mq2 w of
                                                                                                Reveal aW Refl -> case toposRevealPair xW aW of
                                                                                                    Reveal xaW Refl -> case applySHSpec fromQ w of
                                                                                                        Reveal fPair Refl -> case pairView fPair of
                                                                                                            MkPairView _ _ Refl Refl Refl ->
                                                                                                                respectsSH toQ xaW fPair (MkEqS (MkProdSetoidEq (sSym @x (eqFQ1 w)) (sSym @a (eqFQ2 w))))
                                                                                                                    ~==~ eqTF w
                                                                                 in case compSpec @_ @SetoidHom h toQ of
                                                                                        Reveal h' Refl ->
                                                                                            setoidExpRunCurry prodEAUniv mq1 mq2 toQ h h' Refl (Reveal h' Refl) eqToQ1 eqToQ2 eqRound
                )
        )

-- | Exponential object @ExpObjSetoid a b@ in 'SetoidHom'.
setoidExponential ::
    forall (a :: Type) (b :: Type).
    (IsSetoid a, IsSetoid b) =>
    SomeExponential SetoidHom a b
setoidExponential =
    withSetoidOp
        (toposFstOp @(ExpObjSetoid a b) @a)
        ( \ @fOp mpi1 Refl ->
            withSetoidOp
                (toposSndOp @(ExpObjSetoid a b) @a)
                ( \ @sOp mpi2 Refl ->
                    let prodEA = mkTransparentProd @(ExpObjSetoid a b) @a @fOp @sOp mpi1 Refl mpi2 Refl
                     in withSetoidOp
                            (expEvalOp @a @b)
                            ( \evM Refl ->
                                MkSomeExponential
                                    ( MkExponential
                                        prodEA
                                        (Reveal evM Refl)
                                        (\prodXA h -> setoidExpMed prodEA prodXA h)
                                    )
                            )
                )
        )

-- | 'SetoidHom' is a Cartesian closed category.
setoidCCC :: CCC SetoidHom
setoidCCC =
    MkCCC
        (MkSomeTerminal setoidTerminal)
        (\ @a @b -> case setoidProduct @a @b of MkBinProductAt p -> MkSomeBinProduct p)
        (\ @a @b -> setoidExponential @a @b)

-- ---------------------------------------------------------------------------
-- Subobject classifiers and elementary topoi
-- ---------------------------------------------------------------------------

-- | Classification of a monomorphism @m : s -> x@ by a characteristic morphism @chi : x -> omega@.
data ClassifyResult
    (hom :: obj -> obj -> Type)
    (one :: obj)
    (omega :: obj)
    (trueMor :: hom one omega)
    (s :: obj)
    (x :: obj)
    (m :: hom s x)
    where
    -- | Characteristic morphism @chi : x -> omega@, pullback square, and uniqueness witness.
    MkClassifyResult ::
        forall {obj} {hom :: obj -> obj -> Type} {one :: obj} {omega :: obj} {trueMor :: hom one omega}
               {s :: obj} {x :: obj} {m :: hom s x}
               (chi :: hom x omega) (bangS :: hom s one).
        Inspect chi ->
        Inspect bangS ->
        Pullback hom x one omega chi trueMor s m bangS ->
        ( foreach (chi' :: hom x omega) ->
          foreach (bangS' :: hom s one) ->
          Pullback hom x one omega chi' trueMor s m bangS' ->
          EqMor hom x omega chi' chi
        ) ->
        ClassifyResult hom one omega trueMor s x m

-- | A subobject classifier @(omega, trueMor)@ over a terminal object @one@.
data SubobjectClassifier
    (hom :: obj -> obj -> Type)
    (one :: obj)
    (omega :: obj)
    (trueMor :: hom one omega)
    where
    -- | Construct a subobject classifier from a terminal object, @true : one -> omega@, and mono classification.
    MkSubobjectClassifier ::
        forall {obj} {hom :: obj -> obj -> Type} {one :: obj} {omega :: obj} {trueMor :: hom one omega}.
        (GenCat hom, CatObj hom one, CatObj hom omega) =>
        Terminal hom one ->
        Inspect trueMor ->
        ( forall (s :: obj) (x :: obj).
          (CatObj hom s, CatObj hom x) =>
          foreach (m :: hom s x) ->
          IsMono hom s x m ->
          ClassifyResult hom one omega trueMor s x m
        ) ->
        SubobjectClassifier hom one omega trueMor

idTruePullback ::
    forall {obj} {hom :: obj -> obj -> Type} {one :: obj} {omega :: obj}.
    (GenCat hom, CatObj hom one, CatObj hom omega) =>
    foreach (trueM :: hom one omega) ->
    Pullback hom omega one omega (IdMor hom omega) trueM one trueM (IdMor hom one)
idTruePullback trueM =
    case idSpec @_ @hom @one of
        Reveal id1 Refl ->
            MkPullback
                (Reveal trueM Refl)
                (Reveal id1 Refl)
                (idLeftE trueM ~== eqSym (idRightE trueM))
                ( \ @_ h1 h2 eqH ->
                    MkPullbackMediator
                        (Reveal h2 Refl)
                        (eqSym eqH ~== idLeftE h1)
                        (idLeftE h2)
                        (\v _ eqV2 -> eqSym (idLeftE v) ~== eqV2)
                )

-- | Any two subobject classifiers in a category are uniquely isomorphic.
subobjectClassifierUnique ::
    forall {obj} {hom :: obj -> obj -> Type}
           {one1 :: obj} {om1 :: obj} {t1 :: hom one1 om1}
           {one2 :: obj} {om2 :: obj} {t2 :: hom one2 om2}.
    SubobjectClassifier hom one1 om1 t1 ->
    SubobjectClassifier hom one2 om2 t2 ->
    GenCatIso hom om1 om2
subobjectClassifierUnique (MkSubobjectClassifier term1 (Reveal mt1 Refl) class1) (MkSubobjectClassifier term2 (Reveal mt2 Refl) class2) =
    case class2 mt1 (terminalDomainIsMono term1 mt1) of
        MkClassifyResult (Reveal to Refl) _ pbL _ ->
            case class1 mt2 (terminalDomainIsMono term2 mt2) of
                MkClassifyResult (Reveal from Refl) _ pbR _ ->
                    case class1 mt1 (terminalDomainIsMono term1 mt1) of
                        MkClassifyResult _ _ _ uniq1Self ->
                            case class2 mt2 (terminalDomainIsMono term2 mt2) of
                                MkClassifyResult _ _ _ uniq2Self ->
                                    case compSpec @_ @hom from to of
                                        Reveal ft Refl -> case compSpec @_ @hom to from of
                                            Reveal tf Refl -> case idSpec @_ @hom @om1 of
                                                Reveal id1 Refl -> case idSpec @_ @hom @om2 of
                                                    Reveal id2 Refl -> case idSpec @_ @hom @one1 of
                                                        Reveal idOne1 Refl -> case idSpec @_ @hom @one2 of
                                                            Reveal idOne2 Refl ->
                                                                let pb11 = pullbackPasting to from mt1 pbL pbR
                                                                    pb22 = pullbackPasting from to mt2 pbR pbL
                                                                 in case pb11 of
                                                                        MkPullback _ (Reveal vu1 Refl) _ _ -> case pb22 of
                                                                            MkPullback _ (Reveal vu2 Refl) _ _ ->
                                                                                MkGenCatIso
                                                                                    ( Pair
                                                                                        to
                                                                                        ( Pair
                                                                                            from
                                                                                            ( MkIsGenCatIso
                                                                                                (uniq1Self ft vu1 pb11 ~== eqSym (uniq1Self id1 idOne1 (idTruePullback mt1)))
                                                                                                (uniq2Self tf vu2 pb22 ~== eqSym (uniq2Self id2 idOne2 (idTruePullback mt2)))
                                                                                            )
                                                                                        )
                                                                                    )

-- | An elementary topos: finite limits, Cartesian closure, and a subobject classifier.
data ElementaryTopos (hom :: obj -> obj -> Type) where
    -- | Construct an elementary topos from finite limits, a CCC structure, and a subobject classifier.
    MkElementaryTopos ::
        forall {obj} {hom :: obj -> obj -> Type} (one :: obj) (omega :: obj) (trueMor :: hom one omega).
        HasFiniteLimits hom ->
        CCC hom ->
        SubobjectClassifier hom one omega trueMor ->
        ElementaryTopos hom

-- ---------------------------------------------------------------------------
-- Internal logic in any elementary topos
-- ---------------------------------------------------------------------------

-- | Result of constructing internal equality @eq_x : x x x -> omega@ in a topos.
data ToposEqResult (hom :: obj -> obj -> Type) (x :: obj) where
    -- | Product @x x x@, diagonal @delta@, and classifying equality morphism @eq_x : x x x -> omega@.
    MkToposEqResult ::
        forall {obj} {hom :: obj -> obj -> Type} {x :: obj}
               (one :: obj) (omega :: obj) (trueMor :: hom one omega)
               (p :: obj) (pi1 :: hom p x) (pi2 :: hom p x) (delta :: hom x p).
        BinProduct hom x x p pi1 pi2 ->
        Inspect delta ->
        ClassifyResult hom one omega trueMor x p delta ->
        ToposEqResult hom x

-- | Internal equality morphism @eq_x : x x x -> omega@ classifying the diagonal @<id, id> : x -> x x x@.
toposEquality ::
    forall {obj} {hom :: obj -> obj -> Type} (x :: obj).
    (CatObj hom x) =>
    ElementaryTopos hom ->
    ToposEqResult hom x
toposEquality (MkElementaryTopos (MkHasFiniteLimits _ mkProd _) _ (MkSubobjectClassifier _ _ classify)) =
    case mkProd @x @x of
        MkSomeBinProduct prod@(MkBinProduct _ _ univ) ->
            case idSpec @_ @hom @x of
                Reveal idX Refl -> case univ @x idX idX of
                    MkProductMediator (Reveal delta Refl) eq1 _ _ ->
                        MkToposEqResult prod (Reveal delta Refl) (classify delta (diagIsMono prod delta eq1))

-- | Result of constructing a binary internal-logic connective @op : omega x omega -> omega@ in a topos.
data ToposBinaryOp (hom :: obj -> obj -> Type) where
    -- | Product @omega x omega@, classified subobject @s -> omega x omega@, and characteristic operation @omega x omega -> omega@.
    MkToposBinaryOp ::
        forall {obj} {hom :: obj -> obj -> Type}
               (one :: obj) (omega :: obj) (trueMor :: hom one omega)
               (p :: obj) (pi1 :: hom p omega) (pi2 :: hom p omega)
               (s :: obj) (subM :: hom s p).
        BinProduct hom omega omega p pi1 pi2 ->
        Inspect subM ->
        ClassifyResult hom one omega trueMor s p subM ->
        ToposBinaryOp hom

-- | Internal conjunction @and : omega x omega -> omega@ classifying @<true, true> : 1 -> omega x omega@.
toposAnd ::
    forall {obj} {hom :: obj -> obj -> Type}.
    ElementaryTopos hom ->
    ToposBinaryOp hom
toposAnd (MkElementaryTopos (MkHasFiniteLimits _ mkProd _) _ (MkSubobjectClassifier term (Reveal mt Refl) classify)) =
    case mkProd of
        MkSomeBinProduct prod@(MkBinProduct _ _ univ) ->
            case univ mt mt of
                MkProductMediator (Reveal tt Refl) _ _ _ ->
                    MkToposBinaryOp prod (Reveal tt Refl) (classify tt (terminalDomainIsMono term tt))

-- | Internal implication @imp : omega x omega -> omega@ classifying the equalizer of @and@ and @pi1@.
toposImp ::
    forall {obj} {hom :: obj -> obj -> Type}.
    ElementaryTopos hom ->
    ToposBinaryOp hom
toposImp (MkElementaryTopos (MkHasFiniteLimits _ mkProd mkEq) _ (MkSubobjectClassifier term (Reveal mt Refl) classify)) =
    case mkProd of
        MkSomeBinProduct prod@(MkBinProduct (Reveal mp1 Refl) _ univ) ->
            case univ mt mt of
                MkProductMediator (Reveal tt Refl) _ _ _ ->
                    case classify tt (terminalDomainIsMono term tt) of
                        MkClassifyResult (Reveal andM Refl) _ _ _ ->
                            case mkEq andM mp1 of
                                MkSomeEqualizer eq@(MkEqualizer (Reveal leM Refl) _ _) ->
                                    MkToposBinaryOp prod (Reveal leM Refl) (classify leM (equalizerIsMono andM mp1 eq))

-- | Existential package of the power object @P(x) = omega^x@ in an elementary topos.
data ToposPowerResult (hom :: obj -> obj -> Type) (x :: obj) where
    -- | Exponential object @omega^x@ for the subobject classifier @omega@.
    MkToposPowerResult ::
        forall {obj} {hom :: obj -> obj -> Type} {x :: obj} (omega :: obj).
        SomeExponential hom x omega ->
        ToposPowerResult hom x

-- | Construct the power object @P(x) = omega^x@ for any object @x@ in an elementary topos.
toposPowerObj ::
    forall {obj} {hom :: obj -> obj -> Type} (x :: obj).
    (CatObj hom x) =>
    ElementaryTopos hom ->
    ToposPowerResult hom x
toposPowerObj (MkElementaryTopos @_ @omega @_ _ (MkCCC _ _ mkExp) (MkSubobjectClassifier _ _ _)) =
    MkToposPowerResult (mkExp @x @omega)

-- ---------------------------------------------------------------------------
-- Heyting algebras and intuitionistic logic
-- ---------------------------------------------------------------------------

-- | Top element of a Heyting algebra tagged by @hTag@.
type family HTop (hTag :: Type) :: a

-- | Bottom element of a Heyting algebra tagged by @hTag@.
type family HBot (hTag :: Type) :: a

-- | Meet (conjunction) of a Heyting algebra tagged by @hTag@.
type family HMeet (hTag :: Type) (x :: a) (y :: a) :: a

-- | Join (disjunction) of a Heyting algebra tagged by @hTag@.
type family HJoin (hTag :: Type) (x :: a) (y :: a) :: a

-- | Heyting implication of a Heyting algebra tagged by @hTag@.
type family HImp (hTag :: Type) (x :: a) (y :: a) :: a

-- | Intuitionistic negation @~x = (x => bot)@ in a Heyting algebra.
type HNeg (hTag :: Type) (x :: a) = HImp hTag x (HBot hTag)

-- | Mutual entailment @x <= y@ and @y <= x@ in a preorder @le@.
data HEquiv (le :: a -> a -> Type) (x :: a) (y :: a) where
    -- | Pair of opposite entailments witnessing logical equivalence.
    MkHEquiv ::
        forall {a :: Type} {le :: a -> a -> Type} {x :: a} {y :: a}.
        le x y ->
        le y x ->
        HEquiv le x y

-- | A constructive Heyting algebra tagged by @hTag@ over carrier @a@ with entailment @le@.
data HeytingAlgebra (hTag :: Type) (a :: Type) (le :: a -> a -> Type) where
    -- | Construct a Heyting algebra from preorder laws, bounds, meet, join, and residuated implication.
    MkHeytingAlgebra ::
        forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type}.
        -- | Reflexivity of entailment.
        (forall (x :: a). le x x) ->
        -- | Transitivity of entailment.
        (forall (x :: a) (y :: a) (z :: a). le x y -> le y z -> le x z) ->
        -- | Top is the greatest element.
        (forall (x :: a). le x (HTop hTag)) ->
        -- | Bottom is the least element.
        (forall (x :: a). le (HBot hTag) x) ->
        -- | Left projection of meet.
        (forall (x :: a) (y :: a). le (HMeet hTag x y) x) ->
        -- | Right projection of meet.
        (forall (x :: a) (y :: a). le (HMeet hTag x y) y) ->
        -- | Universal property of meet.
        (forall (z :: a) (x :: a) (y :: a). le z x -> le z y -> le z (HMeet hTag x y)) ->
        -- | Left injection of join.
        (forall (x :: a) (y :: a). le x (HJoin hTag x y)) ->
        -- | Right injection of join.
        (forall (x :: a) (y :: a). le y (HJoin hTag x y)) ->
        -- | Universal property of join.
        (forall (x :: a) (y :: a) (z :: a). le x z -> le y z -> le (HJoin hTag x y) z) ->
        -- | Residuation introduction: @(x /\ y <= z) -> (x <= y => z)@.
        (forall (x :: a) (y :: a) (z :: a). le (HMeet hTag x y) z -> le x (HImp hTag y z)) ->
        -- | Residuation elimination: @(x <= y => z) -> (x /\ y <= z)@.
        (forall (x :: a) (y :: a) (z :: a). le x (HImp hTag y z) -> le (HMeet hTag x y) z) ->
        HeytingAlgebra hTag a le

-- | Intuitionistic modus ponens: @(x => y) /\ x <= y@.
heytingModusPonens ::
    forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type} (x :: a) (y :: a).
    HeytingAlgebra hTag a le ->
    le (HMeet hTag (HImp hTag x y) x) y
heytingModusPonens (MkHeytingAlgebra hRefl _ _ _ _ _ _ _ _ _ _ impElim) =
    impElim @(HImp hTag x y) @x @y (hRefl @(HImp hTag x y))

-- | Double-negation introduction: @x <= ~~x@.
heytingDoubleNegIntro ::
    forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type} (x :: a).
    HeytingAlgebra hTag a le ->
    le x (HNeg hTag (HNeg hTag x))
heytingDoubleNegIntro (MkHeytingAlgebra hRefl hTrans _ _ meetL meetR meetU _ _ _ impIntro impElim) =
    impIntro @x @(HNeg hTag x) @(HBot hTag)
        ( hTrans
            @(HMeet hTag x (HNeg hTag x))
            @(HMeet hTag (HNeg hTag x) x)
            @(HBot hTag)
            (meetU @(HMeet hTag x (HNeg hTag x)) @(HNeg hTag x) @x (meetR @x @(HNeg hTag x)) (meetL @x @(HNeg hTag x)))
            (impElim @(HNeg hTag x) @x @(HBot hTag) (hRefl @(HNeg hTag x)))
        )

-- | Contrapositive: @(x <= y) -> (~y <= ~x)@.
heytingContrapositive ::
    forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type} {x :: a} {y :: a}.
    HeytingAlgebra hTag a le ->
    le x y ->
    le (HNeg hTag y) (HNeg hTag x)
heytingContrapositive (MkHeytingAlgebra hRefl hTrans _ _ meetL meetR meetU _ _ _ impIntro impElim) xy =
    impIntro @(HNeg hTag y) @x @(HBot hTag)
        ( hTrans
            @(HMeet hTag (HNeg hTag y) x)
            @(HMeet hTag (HNeg hTag y) y)
            @(HBot hTag)
            ( meetU
                @(HMeet hTag (HNeg hTag y) x)
                @(HNeg hTag y)
                @y
                (meetL @(HNeg hTag y) @x)
                (hTrans @(HMeet hTag (HNeg hTag y) x) @x @y (meetR @(HNeg hTag y) @x) xy)
            )
            (impElim @(HNeg hTag y) @y @(HBot hTag) (hRefl @(HNeg hTag y)))
        )

-- | Triple negation collapses: @~~~x <=> ~x@.
heytingTripleNeg ::
    forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type} (x :: a).
    HeytingAlgebra hTag a le ->
    HEquiv le (HNeg hTag (HNeg hTag (HNeg hTag x))) (HNeg hTag x)
heytingTripleNeg h =
    MkHEquiv
        (heytingContrapositive h (heytingDoubleNegIntro @x h))
        (heytingDoubleNegIntro @(HNeg hTag x) h)

-- | Non-contradiction: @x /\ ~x <= bot@.
heytingNonContradiction ::
    forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type} (x :: a).
    HeytingAlgebra hTag a le ->
    le (HMeet hTag x (HNeg hTag x)) (HBot hTag)
heytingNonContradiction (MkHeytingAlgebra hRefl hTrans _ _ meetL meetR meetU _ _ _ _ impElim) =
    hTrans
        @(HMeet hTag x (HNeg hTag x))
        @(HMeet hTag (HNeg hTag x) x)
        @(HBot hTag)
        (meetU @(HMeet hTag x (HNeg hTag x)) @(HNeg hTag x) @x (meetR @x @(HNeg hTag x)) (meetL @x @(HNeg hTag x)))
        (impElim @(HNeg hTag x) @x @(HBot hTag) (hRefl @(HNeg hTag x)))

-- | Intuitionistic De Morgan law for disjunction: @~(x \/ y) <=> (~x /\ ~y)@.
heytingDeMorganOr ::
    forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type} (x :: a) (y :: a).
    HeytingAlgebra hTag a le ->
    HEquiv le (HNeg hTag (HJoin hTag x y)) (HMeet hTag (HNeg hTag x) (HNeg hTag y))
heytingDeMorganOr h@(MkHeytingAlgebra hRefl hTrans _ _ meetL meetR meetU joinL joinR joinU impIntro impElim) =
    MkHEquiv
        ( meetU
            @(HNeg hTag (HJoin hTag x y))
            @(HNeg hTag x)
            @(HNeg hTag y)
            (heytingContrapositive h (joinL @x @y))
            (heytingContrapositive h (joinR @x @y))
        )
        ( impIntro
            @(HMeet hTag (HNeg hTag x) (HNeg hTag y))
            @(HJoin hTag x y)
            @(HBot hTag)
            ( hTrans
                @(HMeet hTag (HMeet hTag (HNeg hTag x) (HNeg hTag y)) (HJoin hTag x y))
                @(HMeet hTag (HJoin hTag x y) (HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                @(HBot hTag)
                ( meetU
                    @(HMeet hTag (HMeet hTag (HNeg hTag x) (HNeg hTag y)) (HJoin hTag x y))
                    @(HJoin hTag x y)
                    @(HMeet hTag (HNeg hTag x) (HNeg hTag y))
                    (meetR @(HMeet hTag (HNeg hTag x) (HNeg hTag y)) @(HJoin hTag x y))
                    (meetL @(HMeet hTag (HNeg hTag x) (HNeg hTag y)) @(HJoin hTag x y))
                )
                ( impElim
                    @(HJoin hTag x y)
                    @(HMeet hTag (HNeg hTag x) (HNeg hTag y))
                    @(HBot hTag)
                    ( joinU
                        @x
                        @y
                        @(HImp hTag (HMeet hTag (HNeg hTag x) (HNeg hTag y)) (HBot hTag))
                        ( impIntro
                            @x
                            @(HMeet hTag (HNeg hTag x) (HNeg hTag y))
                            @(HBot hTag)
                            ( hTrans
                                @(HMeet hTag x (HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                @(HMeet hTag (HNeg hTag x) x)
                                @(HBot hTag)
                                ( meetU
                                    @(HMeet hTag x (HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                    @(HNeg hTag x)
                                    @x
                                    ( hTrans
                                        @(HMeet hTag x (HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                        @(HMeet hTag (HNeg hTag x) (HNeg hTag y))
                                        @(HNeg hTag x)
                                        (meetR @x @(HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                        (meetL @(HNeg hTag x) @(HNeg hTag y))
                                    )
                                    (meetL @x @(HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                )
                                (impElim @(HNeg hTag x) @x @(HBot hTag) (hRefl @(HNeg hTag x)))
                            )
                        )
                        ( impIntro
                            @y
                            @(HMeet hTag (HNeg hTag x) (HNeg hTag y))
                            @(HBot hTag)
                            ( hTrans
                                @(HMeet hTag y (HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                @(HMeet hTag (HNeg hTag y) y)
                                @(HBot hTag)
                                ( meetU
                                    @(HMeet hTag y (HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                    @(HNeg hTag y)
                                    @y
                                    ( hTrans
                                        @(HMeet hTag y (HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                        @(HMeet hTag (HNeg hTag x) (HNeg hTag y))
                                        @(HNeg hTag y)
                                        (meetR @y @(HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                        (meetR @(HNeg hTag x) @(HNeg hTag y))
                                    )
                                    (meetL @y @(HMeet hTag (HNeg hTag x) (HNeg hTag y)))
                                )
                                (impElim @(HNeg hTag y) @y @(HBot hTag) (hRefl @(HNeg hTag y)))
                            )
                        )
                    )
                )
            )
        )

-- | Constructive direction of De Morgan's law for conjunction: @(~x \/ ~y) <= ~(x /\ y)@.
heytingDeMorganAndWeak ::
    forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type} (x :: a) (y :: a).
    HeytingAlgebra hTag a le ->
    le (HJoin hTag (HNeg hTag x) (HNeg hTag y)) (HNeg hTag (HMeet hTag x y))
heytingDeMorganAndWeak h@(MkHeytingAlgebra _ _ _ _ meetL meetR _ _ _ joinU _ _) =
    joinU
        @(HNeg hTag x)
        @(HNeg hTag y)
        @(HNeg hTag (HMeet hTag x y))
        (heytingContrapositive h (meetL @x @y))
        (heytingContrapositive h (meetR @x @y))

-- | Every Heyting algebra is distributive: @x /\ (y \/ z) <=> (x /\ y) \/ (x /\ z)@.
heytingMeetDistributesOverJoin ::
    forall {hTag :: Type} {a :: Type} {le :: a -> a -> Type} (x :: a) (y :: a) (z :: a).
    HeytingAlgebra hTag a le ->
    HEquiv le (HMeet hTag x (HJoin hTag y z)) (HJoin hTag (HMeet hTag x y) (HMeet hTag x z))
heytingMeetDistributesOverJoin (MkHeytingAlgebra _ hTrans _ _ meetL meetR meetU joinL joinR joinU impIntro impElim) =
    MkHEquiv
        ( hTrans
            @(HMeet hTag x (HJoin hTag y z))
            @(HMeet hTag (HJoin hTag y z) x)
            @(HJoin hTag (HMeet hTag x y) (HMeet hTag x z))
            (meetU @(HMeet hTag x (HJoin hTag y z)) @(HJoin hTag y z) @x (meetR @x @(HJoin hTag y z)) (meetL @x @(HJoin hTag y z)))
            ( impElim
                @(HJoin hTag y z)
                @x
                @(HJoin hTag (HMeet hTag x y) (HMeet hTag x z))
                ( joinU
                    @y
                    @z
                    @(HImp hTag x (HJoin hTag (HMeet hTag x y) (HMeet hTag x z)))
                    ( impIntro
                        @y
                        @x
                        @(HJoin hTag (HMeet hTag x y) (HMeet hTag x z))
                        ( hTrans
                            @(HMeet hTag y x)
                            @(HMeet hTag x y)
                            @(HJoin hTag (HMeet hTag x y) (HMeet hTag x z))
                            (meetU @(HMeet hTag y x) @x @y (meetR @y @x) (meetL @y @x))
                            (joinL @(HMeet hTag x y) @(HMeet hTag x z))
                        )
                    )
                    ( impIntro
                        @z
                        @x
                        @(HJoin hTag (HMeet hTag x y) (HMeet hTag x z))
                        ( hTrans
                            @(HMeet hTag z x)
                            @(HMeet hTag x z)
                            @(HJoin hTag (HMeet hTag x y) (HMeet hTag x z))
                            (meetU @(HMeet hTag z x) @x @z (meetR @z @x) (meetL @z @x))
                            (joinR @(HMeet hTag x y) @(HMeet hTag x z))
                        )
                    )
                )
            )
        )
        ( joinU
            @(HMeet hTag x y)
            @(HMeet hTag x z)
            @(HMeet hTag x (HJoin hTag y z))
            (meetU @(HMeet hTag x y) @x @(HJoin hTag y z) (meetL @x @y) (hTrans @(HMeet hTag x y) @y @(HJoin hTag y z) (meetR @x @y) (joinL @y @z)))
            (meetU @(HMeet hTag x z) @x @(HJoin hTag y z) (meetL @x @z) (hTrans @(HMeet hTag x z) @z @(HJoin hTag y z) (meetR @x @z) (joinR @y @z)))
        )

-- ---------------------------------------------------------------------------
-- Concrete Heyting algebras and setoid truth values
-- ---------------------------------------------------------------------------

-- | Propositional Boolean formulas built from 'Bool' literals and logical connectives.
data BoolForm
    = -- | Atomic Boolean truth literal.
      BLit Bool
    | -- | Boolean conjunction.
      BAnd BoolForm BoolForm
    | -- | Boolean disjunction.
      BOr BoolForm BoolForm
    | -- | Boolean implication.
      BImp BoolForm BoolForm

-- | Constructive truth evidence for a 'BoolForm'.
data BVal (b :: BoolForm) where
    -- | Truth witness for @BLit True@.
    VTrue :: BVal ('BLit 'True)
    -- | Truth witness for conjunction.
    VAnd :: forall {x :: BoolForm} {y :: BoolForm}. BVal x -> BVal y -> BVal ('BAnd x y)
    -- | Left truth witness for disjunction.
    VOrL :: forall {x :: BoolForm} {y :: BoolForm}. BVal x -> BVal ('BOr x y)
    -- | Right truth witness for disjunction.
    VOrR :: forall {x :: BoolForm} {y :: BoolForm}. BVal y -> BVal ('BOr x y)
    -- | Truth witness for implication.
    VImp :: forall {x :: BoolForm} {y :: BoolForm}. (BVal x -> BVal y) -> BVal ('BImp x y)

bFalseElim :: forall {r :: Type}. BVal ('BLit 'False) -> r
bFalseElim v = case v of {}

-- | Constructive decision procedure for any 'BoolForm'.
bDecide :: foreach (b :: BoolForm) -> Either (BVal b) (BVal b -> Void)
bDecide (BLit True) = Left VTrue
bDecide (BLit False) = Right bFalseElim
bDecide (BAnd x y) =
    case bDecide x of
        Left vx -> case bDecide y of
            Left vy -> Left (VAnd vx vy)
            Right ny -> Right (\(VAnd _ vy) -> ny vy)
        Right nx -> Right (\(VAnd vx _) -> nx vx)
bDecide (BOr x y) =
    case bDecide x of
        Left vx -> Left (VOrL vx)
        Right nx -> case bDecide y of
            Left vy -> Left (VOrR vy)
            Right ny -> Right (\v -> case v of VOrL vx -> nx vx; VOrR vy -> ny vy)
bDecide (BImp x y) =
    case bDecide y of
        Left vy -> Left (VImp (\_ -> vy))
        Right ny -> case bDecide x of
            Left vx -> Right (\(VImp f) -> ny (f vx))
            Right nx -> Left (VImp (\vx -> absurd (nx vx)))

-- | Tag for the Boolean (hence Heyting) algebra on 'BoolForm'.
data BoolHeyting

type instance HTop BoolHeyting = 'BLit 'True
type instance HBot BoolHeyting = 'BLit 'False
type instance HMeet BoolHeyting x y = 'BAnd x y
type instance HJoin BoolHeyting x y = 'BOr x y
type instance HImp BoolHeyting x y = 'BImp x y

-- | Boolean entailment order on 'BoolForm'.
data BoolLE (x :: BoolForm) (y :: BoolForm) where
    -- | Construct entailment @x <= y@ as a truth-preserving map @BVal x -> BVal y@.
    MkBoolLE :: forall {x :: BoolForm} {y :: BoolForm}. (BVal x -> BVal y) -> BoolLE x y

-- | Heyting (and Boolean) algebra structure on 'BoolForm'.
boolHeytingAlgebra :: HeytingAlgebra BoolHeyting BoolForm BoolLE
boolHeytingAlgebra =
    MkHeytingAlgebra
        (MkBoolLE (\v -> v))
        (\(MkBoolLE f) (MkBoolLE g) -> MkBoolLE (\v -> g (f v)))
        (MkBoolLE (\_ -> VTrue))
        (MkBoolLE bFalseElim)
        (MkBoolLE (\(VAnd vx _) -> vx))
        (MkBoolLE (\(VAnd _ vy) -> vy))
        (\(MkBoolLE f) (MkBoolLE g) -> MkBoolLE (\vz -> VAnd (f vz) (g vz)))
        (MkBoolLE VOrL)
        (MkBoolLE VOrR)
        ( \(MkBoolLE f) (MkBoolLE g) ->
            MkBoolLE (\v -> case v of VOrL vx -> f vx; VOrR vy -> g vy)
        )
        (\(MkBoolLE f) -> MkBoolLE (\vx -> VImp (\vy -> f (VAnd vx vy))))
        (\(MkBoolLE f) -> MkBoolLE (\(VAnd vx vy) -> case f vx of VImp g -> g vy))

-- | Law of excluded middle in the Boolean algebra 'BoolForm': @top <= b \/ ~b@.
boolExcludedMiddle ::
    foreach (b :: BoolForm) ->
    BoolLE (HTop BoolHeyting) (HJoin BoolHeyting b (HNeg BoolHeyting b))
boolExcludedMiddle b =
    case bDecide b of
        Left vb -> MkBoolLE (\_ -> VOrL vb)
        Right nb -> MkBoolLE (\_ -> VOrR (VImp (\vb -> absurd (nb vb))))

-- | Double-negation elimination in the Boolean algebra 'BoolForm': @~~b <= b@.
boolDoubleNegElim ::
    foreach (b :: BoolForm) ->
    BoolLE (HNeg BoolHeyting (HNeg BoolHeyting b)) b
boolDoubleNegElim b =
    case bDecide b of
        Left vb -> MkBoolLE (\_ -> vb)
        Right nb -> MkBoolLE (\(VImp nn) -> bFalseElim (nn (VImp (\vb -> absurd (nb vb)))))

-- ---------------------------------------------------------------------------
-- Constructive proposition setoid PropSetoid
-- ---------------------------------------------------------------------------

-- | Witness that @x :: SCarrier cod@ lies in the image of @m :: SetoidHom dom cod@.
data InImage (dom :: Type) (cod :: Type) (m :: SetoidHom dom cod) (x :: SCarrier cod) where
    -- | Preimage @s :: SCarrier dom@ with @m s == x@ in @cod@.
    MkInImage ::
        forall {dom :: Type} {cod :: Type} {m :: SetoidHom dom cod} {x :: SCarrier cod}
               (s :: SCarrier dom).
        Inspect s ->
        EqS cod (ApplySH m s) x ->
        InImage dom cod m x

-- | Constructive truth values for 'SetoidHom' (closed under image predicates and Heyting connectives).
data PropElem where
    -- | Truth.
    PropTrue :: PropElem
    -- | Falsity.
    PropFalse :: PropElem
    -- | Membership in the image of a setoid homomorphism @m :: SetoidHom dom cod@ at @x :: SCarrier cod@.
    PropInImage ::
        forall {dom :: Type} {cod :: Type} {m :: SetoidHom dom cod}.
        Inspect m ->
        SCarrier cod ->
        PropElem
    -- | Conjunction of two propositions.
    PropAnd :: PropElem -> PropElem -> PropElem
    -- | Disjunction of two propositions.
    PropOr :: PropElem -> PropElem -> PropElem
    -- | Implication between two propositions.
    PropImp :: PropElem -> PropElem -> PropElem

-- | Constructive evidence that a 'PropElem' holds.
data PropHolds (p :: PropElem) where
    -- | Evidence for 'PropTrue'.
    HoldsTrue :: PropHolds 'PropTrue
    -- | Evidence for @PropInImage im x@: a preimage witness in 'InImage'.
    HoldsInImage ::
        forall {dom :: Type} {cod :: Type} {m :: SetoidHom dom cod} {im :: Inspect m} {x :: SCarrier cod}.
        InImage dom cod m x ->
        PropHolds ('PropInImage im x)
    -- | Evidence for conjunction.
    HoldsAnd ::
        forall {p :: PropElem} {q :: PropElem}.
        PropHolds p ->
        PropHolds q ->
        PropHolds ('PropAnd p q)
    -- | Left evidence for disjunction.
    HoldsOrL ::
        forall {p :: PropElem} {q :: PropElem}.
        PropHolds p ->
        PropHolds ('PropOr p q)
    -- | Right evidence for disjunction.
    HoldsOrR ::
        forall {p :: PropElem} {q :: PropElem}.
        PropHolds q ->
        PropHolds ('PropOr p q)
    -- | Evidence for implication.
    HoldsImp ::
        forall {p :: PropElem} {q :: PropElem}.
        (PropHolds p -> PropHolds q) ->
        PropHolds ('PropImp p q)

propFalseElim :: forall {r :: Type}. PropHolds 'PropFalse -> r
propFalseElim p = case p of {}

-- | Logical equivalence (iff) between two 'PropElem' values.
data PropIff (p :: PropElem) (q :: PropElem) where
    -- | Construct mutual entailment between @p@ and @q@.
    MkPropIff ::
        forall {p :: PropElem} {q :: PropElem}.
        (PropHolds p -> PropHolds q) ->
        (PropHolds q -> PropHolds p) ->
        PropIff p q

-- | Constructive truth-value setoid of propositions modulo logical equivalence 'PropIff'.
data PropSetoid

type instance SCarrier PropSetoid = PropElem
type instance SEq PropSetoid p q = PropIff p q
type instance SetoidExtra PropSetoid = ()

instance IsSetoid PropSetoid where
    sExtraDict = Dict
    sRefl = MkEqS (MkPropIff (\h -> h) (\h -> h))
    sSym (MkEqS (MkPropIff f g)) = MkEqS (MkPropIff g f)
    sTrans (MkEqS (MkPropIff f1 g1)) (MkEqS (MkPropIff f2 g2)) =
        MkEqS (MkPropIff (\h -> f2 (f1 h)) (\h -> g1 (g2 h)))

-- | Entailment between two 'PropElem' values.
data PropEntails (p :: PropElem) (q :: PropElem) where
    -- | Construct entailment @p <= q@ as a map @PropHolds p -> PropHolds q@.
    MkPropEntails ::
        forall {p :: PropElem} {q :: PropElem}.
        (PropHolds p -> PropHolds q) ->
        PropEntails p q

-- | Tag for the constructive Heyting algebra on 'PropElem'.
data PropHeyting

type instance HTop PropHeyting = 'PropTrue
type instance HBot PropHeyting = 'PropFalse
type instance HMeet PropHeyting p q = 'PropAnd p q
type instance HJoin PropHeyting p q = 'PropOr p q
type instance HImp PropHeyting p q = 'PropImp p q

-- | Constructive Heyting algebra on 'PropElem' under 'PropEntails'.
propHeytingAlgebra :: HeytingAlgebra PropHeyting PropElem PropEntails
propHeytingAlgebra =
    MkHeytingAlgebra
        (MkPropEntails (\h -> h))
        (\(MkPropEntails f) (MkPropEntails g) -> MkPropEntails (\h -> g (f h)))
        (MkPropEntails (\_ -> HoldsTrue))
        (MkPropEntails propFalseElim)
        (MkPropEntails (\(HoldsAnd hp _) -> hp))
        (MkPropEntails (\(HoldsAnd _ hq) -> hq))
        (\(MkPropEntails f) (MkPropEntails g) -> MkPropEntails (\hz -> HoldsAnd (f hz) (g hz)))
        (MkPropEntails HoldsOrL)
        (MkPropEntails HoldsOrR)
        ( \(MkPropEntails f) (MkPropEntails g) ->
            MkPropEntails
                ( \hor -> case hor of
                    HoldsOrL hx -> f hx
                    HoldsOrR hy -> g hy
                )
        )
        (\(MkPropEntails f) -> MkPropEntails (\hx -> HoldsImp (\hy -> f (HoldsAnd hx hy))))
        (\(MkPropEntails f) -> MkPropEntails (\(HoldsAnd hx hy) -> case f hx of HoldsImp g -> g hy))

-- ---------------------------------------------------------------------------
-- Characteristic morphisms into PropSetoid and decidable monos
-- ---------------------------------------------------------------------------

data PropTrueTag

type instance ApplySetoidTag PropTrueTag (DiscreteSetoid ()) PropSetoid _ = 'PropTrue

propTrueOp :: SetoidOp PropTrueTag (DiscreteSetoid ()) PropSetoid
propTrueOp = MkSetoidOp (\_ -> Reveal PropTrue Refl) (\_ _ _ -> sRefl @PropSetoid)

-- | Introduce the canonical truth morphism @true : 1 -> PropSetoid@ in 'SetoidHom' with @ApplySH trueM u :~: 'PropTrue@.
withPropTrue ::
    forall {r :: Type}.
    ( forall (trueM :: SetoidHom (DiscreteSetoid ()) PropSetoid).
      foreach (t :: SetoidHom (DiscreteSetoid ()) PropSetoid) ->
      (t :~: trueM) ->
      (forall (u :: ()). ApplySH trueM u :~: 'PropTrue) ->
      r
    ) ->
    r
withPropTrue k =
    withSetoidOp propTrueOp (\t Refl -> k t Refl Refl)

data PropCharTag (s :: Type) (x :: Type) (m :: SetoidHom s x) (im :: Inspect m)

type instance ApplySetoidTag (PropCharTag s x m im) x PropSetoid z = 'PropInImage im z

revealPropInImage ::
    forall {s :: Type} {x :: Type} {m :: SetoidHom s x}.
    foreach (im :: Inspect m) ->
    foreach (z :: SCarrier x) ->
    Inspect ('PropInImage im z)
revealPropInImage im z = Reveal (PropInImage im z) Refl

propCharOp ::
    forall (s :: Type) (x :: Type).
    (IsSetoid s, IsSetoid x) =>
    foreach (m :: SetoidHom s x) ->
    foreach (im :: Inspect m) ->
    SetoidOp (PropCharTag s x m im) x PropSetoid
propCharOp _ im =
    MkSetoidOp
        (revealPropInImage im)
        ( \_ _ eqZ ->
            MkEqS
                ( MkPropIff
                    (\(HoldsInImage (MkInImage rs eqMS)) -> HoldsInImage (MkInImage rs (eqMS ~==~ eqZ)))
                    (\(HoldsInImage (MkInImage rs eqMS)) -> HoldsInImage (MkInImage rs (eqMS ~==~ sSym @x eqZ)))
                )
        )

-- | Commuting characteristic square for a setoid homomorphism @m : s -> x@ into 'PropSetoid'.
data PropCharSquare (trueM :: SetoidHom (DiscreteSetoid ()) PropSetoid) (s :: Type) (x :: Type) (m :: SetoidHom s x) where
    -- | Characteristic morphism @chi : x -> PropSetoid@, terminal arrow @!_s : s -> 1@, and square @chi . m == trueM . !_s@.
    MkPropCharSquare ::
        forall {trueM :: SetoidHom (DiscreteSetoid ()) PropSetoid} {s :: Type} {x :: Type} {m :: SetoidHom s x}
               (chi :: SetoidHom x PropSetoid) (bangS :: SetoidHom s (DiscreteSetoid ())).
        Inspect chi ->
        Inspect bangS ->
        EqMor SetoidHom s PropSetoid (SetoidComp chi m) (SetoidComp trueM bangS) ->
        PropCharSquare trueM s x m

propCharMorRun ::
    forall {trueM :: SetoidHom (DiscreteSetoid ()) PropSetoid} {s :: Type} {x :: Type}.
    (IsSetoid s, IsSetoid x) =>
    (forall (u :: ()). ApplySH trueM u :~: 'PropTrue) ->
    foreach (m :: SetoidHom s x) ->
    foreach (im :: Inspect m) ->
    PropCharSquare trueM s x m
propCharMorRun trueEq m im =
    case setoidTerminal of
        MkTerminal term ->
            case term @s of
                MkTerminalMor (Reveal bangS Refl) _ ->
                    withSetoidOp
                        (propCharOp @s @x m im)
                        ( \chi Refl ->
                            MkPropCharSquare
                                (Reveal chi Refl)
                                (Reveal bangS Refl)
                                ( MkEqMor
                                    ( MkSetoidHomEq
                                        ( \a ->
                                            case trueEq @(ApplySH bangS a) of
                                                Refl ->
                                                    MkEqS
                                                        ( MkPropIff
                                                            (\_ -> HoldsTrue)
                                                            (\HoldsTrue -> HoldsInImage (MkInImage (Reveal a Refl) (sRefl @x)))
                                                        )
                                        )
                                    )
                                )
                        )

-- | Construct the characteristic morphism @chi_m : x -> PropSetoid@ and commuting square for any setoid monomorphism.
propCharMor ::
    forall {trueM :: SetoidHom (DiscreteSetoid ()) PropSetoid} {s :: Type} {x :: Type}.
    (IsSetoid s, IsSetoid x) =>
    (forall (u :: ()). ApplySH trueM u :~: 'PropTrue) ->
    foreach (m :: SetoidHom s x) ->
    IsMono SetoidHom s x m ->
    PropCharSquare trueM s x m
propCharMor trueEq m _ = propCharMorRun (\ @u -> trueEq @u) m (Reveal m Refl)

-- | A split monomorphism (section @m : s -> x@ with a retraction @r : x -> s@ satisfying @r . m == id_s@).
data SplitMono (s :: Type) (x :: Type) (m :: SetoidHom s x) where
    -- | Package a retraction @r : x -> s@ and proof @r . m == id_s@.
    MkSplitMono ::
        forall {s :: Type} {x :: Type} {m :: SetoidHom s x} (r :: SetoidHom x s).
        (IsSetoid s, IsSetoid x) =>
        Inspect r ->
        EqMor SetoidHom s s (SetoidComp r m) SetoidId ->
        SplitMono s x m

-- | Every split monomorphism in 'SetoidHom' is a monomorphism.
splitMonoIsMono ::
    forall {s :: Type} {x :: Type}.
    foreach (m :: SetoidHom s x) ->
    SplitMono s x m ->
    IsMono SetoidHom s x m
splitMonoIsMono m (MkSplitMono (Reveal r Refl) retEq) =
    MkIsMono
        ( \u v eq ->
            case compSpec @_ @SetoidHom m u of
                Reveal mu Refl -> case compSpec @_ @SetoidHom m v of
                    Reveal mv Refl -> case compSpec @_ @SetoidHom r m of
                        Reveal rm Refl -> case idSpec @_ @SetoidHom @s of
                            Reveal idS Refl ->
                                eqSym (idLeftE u)
                                    ~== compCongL idS rm u (eqSym retEq)
                                    ~== compAssocE r m u
                                    ~== compCongR r mu mv eq
                                    ~== eqSym (compAssocE r m v)
                                    ~== compCongL rm idS v retEq
                                    ~== idLeftE v
        )

data ConstElemTag (s :: Type) (a :: SCarrier s)

type instance ApplySetoidTag (ConstElemTag s a) (DiscreteSetoid ()) s _ = a

constElemOp ::
    forall (s :: Type).
    (IsSetoid s) =>
    foreach (a :: SCarrier s) ->
    SetoidOp (ConstElemTag s a) (DiscreteSetoid ()) s
constElemOp a = MkSetoidOp (\_ -> Reveal a Refl) (\_ _ _ -> sRefl @s)

splitMonoPbUniqChi ::
    forall {trueM :: SetoidHom (DiscreteSetoid ()) PropSetoid} {s :: Type} {x :: Type} {m :: SetoidHom s x} {im :: Inspect m}
           {chiOp :: SetoidOp (PropCharTag s x m im) x PropSetoid}.
    (IsSetoid s, IsSetoid x) =>
    (forall (u :: ()). ApplySH trueM u :~: 'PropTrue) ->
    foreach (mM :: SetoidHom s x) ->
    (mM :~: m) ->
    foreach (chi' :: SetoidHom x PropSetoid) ->
    foreach (bangS' :: SetoidHom s (DiscreteSetoid ())) ->
    Pullback SetoidHom x (DiscreteSetoid ()) PropSetoid chi' trueM s mM bangS' ->
    EqMor SetoidHom x PropSetoid chi' (SetoidBase chiOp)
splitMonoPbUniqChi trueEq mM Refl chi' bangS' (MkPullback _ _ (MkEqMor (MkSetoidHomEq sq')) univ') =
    MkEqMor
        ( MkSetoidHomEq
            ( \z ->
                MkEqS
                    ( MkPropIff
                        ( \hz ->
                            withSetoidOp
                                (constElemOp @x z)
                                ( \cz Refl ->
                                    case idSpec @_ @SetoidHom @(DiscreteSetoid ()) of
                                        Reveal idOne Refl ->
                                            let eqCone :: EqMor SetoidHom (DiscreteSetoid ()) PropSetoid (SetoidComp chi' cz) (SetoidComp trueM idOne)
                                                eqCone =
                                                    MkEqMor
                                                        ( MkSetoidHomEq
                                                            ( \u ->
                                                                case trueEq @u of
                                                                    Refl -> MkEqS (MkPropIff (\_ -> HoldsTrue) (\HoldsTrue -> hz))
                                                            )
                                                        )
                                             in case univ' @(DiscreteSetoid ()) cz idOne eqCone of
                                                    MkPullbackMediator (Reveal u Refl) (MkEqMor (MkSetoidHomEq eqMU)) _ _ ->
                                                        case applySHSpec u () of
                                                            Reveal a Refl -> HoldsInImage (MkInImage (Reveal a Refl) (eqMU ()))
                                )
                        )
                        ( \(HoldsInImage (MkInImage (Reveal a Refl) eqMA)) ->
                            case applySHSpec mM a of
                                Reveal ma Refl ->
                                    case respectsSH chi' ma z eqMA of
                                        MkEqS (MkPropIff fwd _) ->
                                            case sq' a of
                                                MkEqS (MkPropIff _ bwd) ->
                                                    case trueEq @(ApplySH bangS' a) of
                                                        Refl -> fwd (bwd HoldsTrue)
                        )
                    )
            )
        )

splitMonoClassifyRun ::
    forall {trueM :: SetoidHom (DiscreteSetoid ()) PropSetoid} {s :: Type} {x :: Type}.
    (forall (u :: ()). ApplySH trueM u :~: 'PropTrue) ->
    foreach (m :: SetoidHom s x) ->
    foreach (im :: Inspect m) ->
    SplitMono s x m ->
    ClassifyResult SetoidHom (DiscreteSetoid ()) PropSetoid trueM s x m
splitMonoClassifyRun trueEq m im sm@(MkSplitMono (Reveal r Refl) (MkEqMor (MkSetoidHomEq retEq))) =
    case setoidTerminal of
        MkTerminal term ->
            case term @s of
                MkTerminalMor (Reveal bangS Refl) _ ->
                    withSetoidOp
                        (propCharOp @s @x m im)
                        ( \chi Refl ->
                            let sq :: EqMor SetoidHom s PropSetoid (SetoidComp chi m) (SetoidComp trueM bangS)
                                sq =
                                    MkEqMor
                                        ( MkSetoidHomEq
                                            ( \a ->
                                                case trueEq @(ApplySH bangS a) of
                                                    Refl ->
                                                        MkEqS
                                                            ( MkPropIff
                                                                (\_ -> HoldsTrue)
                                                                (\HoldsTrue -> HoldsInImage (MkInImage (Reveal a Refl) (sRefl @x)))
                                                            )
                                            )
                                        )
                                monoM = splitMonoIsMono m sm
                                pb :: Pullback SetoidHom x (DiscreteSetoid ()) PropSetoid chi trueM s m bangS
                                pb =
                                    MkPullback
                                        (Reveal m Refl)
                                        (Reveal bangS Refl)
                                        sq
                                        ( \ @u h1 h2 (MkEqMor (MkSetoidHomEq eqCone)) ->
                                            case compSpec @_ @SetoidHom r h1 of
                                                Reveal rh1 Refl -> case compSpec @_ @SetoidHom bangS rh1 of
                                                    Reveal brh1 Refl ->
                                                        let eqM_RH1 :: EqMor SetoidHom u x (SetoidComp m rh1) h1
                                                            eqM_RH1 =
                                                                MkEqMor
                                                                    ( MkSetoidHomEq
                                                                        ( \w ->
                                                                            case eqCone w of
                                                                                MkEqS (MkPropIff _ bwd) ->
                                                                                    case trueEq @(ApplySH h2 w) of
                                                                                        Refl ->
                                                                                            case bwd HoldsTrue of
                                                                                                HoldsInImage (MkInImage (Reveal a Refl) eqMA) ->
                                                                                                    case applySHSpec h1 w of
                                                                                                        Reveal hw Refl -> case applySHSpec m a of
                                                                                                            Reveal ma Refl -> case applySHSpec r hw of
                                                                                                                Reveal rhw Refl -> case applySHSpec r ma of
                                                                                                                    Reveal rma Refl ->
                                                                                                                        respectsSH m rhw rma (respectsSH r hw ma (sSym @x eqMA))
                                                                                                                            ~==~ respectsSH m rma a (retEq a)
                                                                                                                            ~==~ eqMA
                                                                        )
                                                                    )
                                                         in MkPullbackMediator
                                                                (Reveal rh1 Refl)
                                                                eqM_RH1
                                                                (case term @u of MkTerminalMor _ uniqU -> uniqU brh1 ~== eqSym (uniqU h2))
                                                                ( \v eqMV _ ->
                                                                    case monoM of
                                                                        MkIsMono cancelM -> cancelM v rh1 (eqMV ~== eqSym eqM_RH1)
                                                                )
                                        )
                             in MkClassifyResult
                                    (Reveal chi Refl)
                                    (Reveal bangS Refl)
                                    pb
                                    (\chi' bangS' pb' -> splitMonoPbUniqChi (\ @u -> trueEq @u) m Refl chi' bangS' pb')
                        )

-- | Full subobject classification (pullback square and uniqueness of @chi@) for every split monomorphism in 'SetoidHom' via 'PropSetoid'.
splitMonoClassify ::
    forall {trueM :: SetoidHom (DiscreteSetoid ()) PropSetoid} {s :: Type} {x :: Type}.
    (forall (u :: ()). ApplySH trueM u :~: 'PropTrue) ->
    foreach (m :: SetoidHom s x) ->
    SplitMono s x m ->
    ClassifyResult SetoidHom (DiscreteSetoid ()) PropSetoid trueM s x m
splitMonoClassify trueEq m sm = splitMonoClassifyRun (\ @u -> trueEq @u) m (Reveal m Refl) sm

-- ---------------------------------------------------------------------------
-- Concrete verified elementary topos (the terminal category UnitCat)
-- ---------------------------------------------------------------------------

-- | Morphisms of the terminal category @1@ (one object @'()@, one identity morphism).
data UnitCat (a :: ()) (b :: ())
    = -- | Unique morphism of the terminal category.
      UnitMor

-- | Trivial equivalence on 'UnitCat' morphisms.
data UnitCatEq (a :: ()) (b :: ()) (f :: UnitCat a b) (g :: UnitCat a b) where
    -- | Any two morphisms in 'UnitCat' are equal.
    MkUnitCatEq :: forall {a :: ()} {b :: ()} {f :: UnitCat a b} {g :: UnitCat a b}. UnitCatEq a b f g

type instance CatObj UnitCat a = ()
type instance MorEq UnitCat a b f g = UnitCatEq a b f g
type instance IdMor UnitCat a = 'UnitMor
type instance CompMor UnitCat a b c _ _ = 'UnitMor

instance GenCat UnitCat where
    idSpec = Reveal UnitMor Refl
    compSpec UnitMor UnitMor = Reveal UnitMor Refl
    eqRefl = MkEqMor MkUnitCatEq
    eqSym _ = MkEqMor MkUnitCatEq
    eqTrans _ _ = MkEqMor MkUnitCatEq
    compCong _ _ _ _ _ _ = MkEqMor MkUnitCatEq
    idLeftE UnitMor = MkEqMor MkUnitCatEq
    idRightE UnitMor = MkEqMor MkUnitCatEq
    compAssocE UnitMor UnitMor UnitMor = MkEqMor MkUnitCatEq

instance PropagatesObj UnitCat where
    domObj UnitMor = Dict
    codObj UnitMor = Dict

-- | Terminal object in 'UnitCat'.
unitTerminal :: Terminal UnitCat '()
unitTerminal = MkTerminal (MkTerminalMor (Reveal UnitMor Refl) (\_ -> MkEqMor MkUnitCatEq))

-- | Binary product in 'UnitCat'.
unitProduct :: forall {a :: ()} {b :: ()}. BinProduct UnitCat a b '() 'UnitMor 'UnitMor
unitProduct =
    MkBinProduct
        (Reveal UnitMor Refl)
        (Reveal UnitMor Refl)
        (\UnitMor UnitMor -> MkProductMediator (Reveal UnitMor Refl) (MkEqMor MkUnitCatEq) (MkEqMor MkUnitCatEq) (\_ _ _ -> MkEqMor MkUnitCatEq))

-- | Equalizer in 'UnitCat'.
unitEqualizer ::
    forall {a :: ()} {b :: ()}.
    foreach (f :: UnitCat a b) ->
    foreach (g :: UnitCat a b) ->
    Equalizer UnitCat a b f g '() 'UnitMor
unitEqualizer UnitMor UnitMor =
    MkEqualizer
        (Reveal UnitMor Refl)
        (MkEqMor MkUnitCatEq)
        (\UnitMor _ -> MkEqualizerMediator (Reveal UnitMor Refl) (MkEqMor MkUnitCatEq) (\_ _ -> MkEqMor MkUnitCatEq))

-- | Finite limits in 'UnitCat'.
unitHasFiniteLimits :: HasFiniteLimits UnitCat
unitHasFiniteLimits =
    MkHasFiniteLimits
        (MkSomeTerminal unitTerminal)
        (MkSomeBinProduct unitProduct)
        (\f g -> MkSomeEqualizer (unitEqualizer f g))

-- | Cartesian closed structure on 'UnitCat'.
unitCCC :: CCC UnitCat
unitCCC =
    MkCCC
        (MkSomeTerminal unitTerminal)
        (MkSomeBinProduct unitProduct)
        ( MkSomeExponential
            ( MkExponential
                unitProduct
                (Reveal UnitMor Refl)
                ( \(MkBinProduct _ _ _) UnitMor ->
                    MkExpMediator
                        (Reveal UnitMor Refl)
                        (Reveal UnitMor Refl)
                        (MkEqMor MkUnitCatEq)
                        (MkEqMor MkUnitCatEq)
                        (MkEqMor MkUnitCatEq)
                        (\_ _ _ _ _ -> MkEqMor MkUnitCatEq)
                )
            )
        )

-- | Subobject classifier in 'UnitCat'.
unitSubobjectClassifier :: SubobjectClassifier UnitCat '() '() 'UnitMor
unitSubobjectClassifier =
    MkSubobjectClassifier
        unitTerminal
        (Reveal UnitMor Refl)
        ( \UnitMor _ ->
            MkClassifyResult
                (Reveal UnitMor Refl)
                (Reveal UnitMor Refl)
                ( MkPullback
                    (Reveal UnitMor Refl)
                    (Reveal UnitMor Refl)
                    (MkEqMor MkUnitCatEq)
                    ( \UnitMor UnitMor _ ->
                        MkPullbackMediator
                            (Reveal UnitMor Refl)
                            (MkEqMor MkUnitCatEq)
                            (MkEqMor MkUnitCatEq)
                            (\_ _ _ -> MkEqMor MkUnitCatEq)
                    )
                )
                (\_ _ _ -> MkEqMor MkUnitCatEq)
        )

-- | Complete elementary topos structure on the terminal category 'UnitCat'.
unitElementaryTopos :: ElementaryTopos UnitCat
unitElementaryTopos = MkElementaryTopos unitHasFiniteLimits unitCCC unitSubobjectClassifier
