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

{- | Universal constructions, limits, and colimits in setoid-enriched
categories: initial and terminal objects ('Initial', 'Terminal'), binary
products and coproducts ('BinProduct', 'BinCoproduct'), equalizers and
coequalizers ('Equalizer', 'Coequalizer'), pullbacks and pushouts ('Pullback',
'Pushout') with both directions of the pullback pasting lemma
('pullbackPasting', 'pullbackPastingConverse'), general cones, cocones, limits,
and colimits ('ConstF', 'Cone', 'Cocone', 'IsLimit', 'IsColimit'), uniqueness
up to canonical isomorphism, the general theorem that right adjoints preserve
limits ('rightAdjointPreservesLimit') and its corollaries, and concrete
verified limits and colimits in 'HaskCat', 'SetoidHom', and @PreorderMor LE@.
-}
module Data.Category.Limits.Dependent (
    -- * Initial and terminal objects
    InitialMor (..),
    Initial (..),
    initialUnique,
    TerminalMor (..),
    Terminal (..),
    terminalUnique,

    -- * Binary products and coproducts
    ProductMediator (..),
    BinProduct (..),
    productEq,
    productUnique,
    productSym,
    productSymIso,
    productAssocIso,
    CoproductMediator (..),
    BinCoproduct (..),
    coproductEq,
    coproductUnique,
    coproductSym,
    coproductSymIso,

    -- * Equalizers and coequalizers
    EqualizerMediator (..),
    Equalizer (..),
    EqualizerAt (..),
    equalizerUnique,
    CoequalizerMediator (..),
    Coequalizer (..),
    coequalizerUnique,

    -- * Pullbacks, pushouts, and the pullback pasting lemma
    PullbackMediator (..),
    Pullback (..),
    PullbackAt (..),
    pullbackEq,
    pullbackUnique,
    pullbackPasting,
    pullbackPastingConverse,
    PushoutMediator (..),
    Pushout (..),
    pushoutUnique,

    -- * General diagrams, cones, cocones, limits, and colimits
    ConstF,
    ConeApex,
    ConeLeg,
    Cone (..),
    CoconeApex,
    CoconeLeg,
    Cocone (..),
    ConeMediator (..),
    IsLimit (..),
    limitUnique,
    CoconeMediator (..),
    IsColimit (..),
    colimitUnique,

    -- * Right adjoints preserve limits (RAPL) and duals
    RaplAdjConeTag,
    RaplLimLegTag,
    rightAdjointPreservesLimit,
    rightAdjointPreservesTerminal,
    rightAdjointPreservesProduct,
    rightAdjointPreservesPullback,
    leftAdjointPreservesInitial,
    leftAdjointPreservesCoproduct,

    -- * Concrete verified limits and colimits in HaskCat
    haskTerminal,
    haskInitial,
    haskProduct,
    haskCoproduct,

    -- * Concrete verified finite limits in SetoidHom
    setoidTerminal,
    BinProductAt (..),
    setoidProduct,
    EqElemS (..),
    EqElemSVal,
    EqSetoid,
    setoidEqualizer,
    PbElemS (..),
    PbElemSFst,
    PbElemSSnd,
    PbElemSEq (..),
    PbSetoid,
    setoidPullback,

    -- * Concrete verified limits and colimits in the Peano preorder category
    natInitial,
    minNat,
    MinLeftLE,
    MinRightLE,
    natMeetProduct,
    maxNat,
    MaxLeftLE,
    MaxRightLE,
    natJoinCoproduct,
) where

import Data.Category.Adjunction.Dependent (
    Adjunction (..),
    HomAdjFrom,
    HomAdjunction (..),
    adjunctionToHomAdj,
 )
import Data.Category.Dependent (CompMor, IdMor, PreorderMor (..), ThinEq (..))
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
    GenCatIso (..),
    GenFunctor (..),
    HaskCat (..),
    HaskCatEq (..),
    IsGenCatIso (..),
    KnownPeano (..),
    compCongL,
    compCongR,
    evalHaskSpec,
    (~==),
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
 )
import Data.Decision (Void, absurd)
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), cong2, (:~:) (Refl))
import Prelude (Either (..))

{- Note [Universal properties without inline Sigma existentials]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every universal property in this module packages its mediating morphism in a
dedicated GADT ('InitialMor', 'TerminalMor', 'ProductMediator',
'EqualizerMediator', 'PullbackMediator', 'ConeMediator', and their duals) that
quantifies the mediating morphism @u@ existentially alongside an @Inspect u@
witness, the commutation equations, and the uniqueness proof. This avoids
inline @some@ existentials inside poly-kinded GADTs while preserving full
constructive witnesses for runtime computation and equational reasoning.
-}

-- ---------------------------------------------------------------------------
-- Equational composition helpers
-- ---------------------------------------------------------------------------

compStepL ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d) =>
    foreach (h :: hom c d) ->
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    foreach (m :: hom b d) ->
    foreach (k :: hom a d) ->
    EqMor hom b d (CompMor hom b c d h g) m ->
    EqMor hom a d (CompMor hom a b d m f) k ->
    EqMor hom a d (CompMor hom a c d h (CompMor hom a b c g f)) k
compStepL h g f m _ eqHG eqMF =
    case compSpec @_ @hom h g of
        Reveal hg Refl -> eqSym (compAssocE h g f) ~== compCongL hg m f eqHG ~== eqMF

compStepR ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d) =>
    foreach (h :: hom c d) ->
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    foreach (m :: hom a c) ->
    foreach (k :: hom a d) ->
    EqMor hom a c (CompMor hom a b c g f) m ->
    EqMor hom a d (CompMor hom a c d h m) k ->
    EqMor hom a d (CompMor hom a b d (CompMor hom b c d h g) f) k
compStepR h g f m _ eqGF eqHM =
    case compSpec @_ @hom g f of
        Reveal gf Refl -> compAssocE h g f ~== compCongR h gf m eqGF ~== eqHM

-- ---------------------------------------------------------------------------
-- Initial and terminal objects
-- ---------------------------------------------------------------------------

-- | Unique mediating morphism from an initial object @zero@ to @x@.
data InitialMor (hom :: obj -> obj -> Type) (zero :: obj) (x :: obj) where
    MkInitialMor ::
        forall {obj} {hom :: obj -> obj -> Type} {zero :: obj} {x :: obj} (u :: hom zero x).
        Inspect u ->
        (foreach (v :: hom zero x) -> EqMor hom zero x v u) ->
        InitialMor hom zero x

-- | An initial object @zero@ in a setoid-enriched category @hom@.
data Initial (hom :: obj -> obj -> Type) (zero :: obj) where
    MkInitial ::
        forall {obj} {hom :: obj -> obj -> Type} {zero :: obj}.
        (GenCat hom, CatObj hom zero) =>
        (forall (x :: obj). (CatObj hom x) => InitialMor hom zero x) ->
        Initial hom zero

-- | Any two initial objects in @hom@ are uniquely isomorphic.
initialUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {z1 :: obj} {z2 :: obj}.
    Initial hom z1 ->
    Initial hom z2 ->
    GenCatIso hom z1 z2
initialUnique (MkInitial m1) (MkInitial m2) =
    case m1 @z2 of
        MkInitialMor (Reveal f Refl) _ -> case m2 @z1 of
            MkInitialMor (Reveal g Refl) _ -> case m1 @z1 of
                MkInitialMor _ uniq1 -> case m2 @z2 of
                    MkInitialMor _ uniq2 -> case idSpec @_ @hom @z1 of
                        Reveal id1 Refl -> case idSpec @_ @hom @z2 of
                            Reveal id2 Refl -> case compSpec @_ @hom g f of
                                Reveal gf Refl -> case compSpec @_ @hom f g of
                                    Reveal fg Refl ->
                                        MkGenCatIso
                                            ( Pair
                                                f
                                                ( Pair
                                                    g
                                                    ( MkIsGenCatIso
                                                        (uniq1 gf ~== eqSym (uniq1 id1))
                                                        (uniq2 fg ~== eqSym (uniq2 id2))
                                                    )
                                                )
                                            )

-- | Unique mediating morphism from @x@ to a terminal object @one@.
data TerminalMor (hom :: obj -> obj -> Type) (x :: obj) (one :: obj) where
    MkTerminalMor ::
        forall {obj} {hom :: obj -> obj -> Type} {x :: obj} {one :: obj} (u :: hom x one).
        Inspect u ->
        (foreach (v :: hom x one) -> EqMor hom x one v u) ->
        TerminalMor hom x one

-- | A terminal object @one@ in a setoid-enriched category @hom@.
data Terminal (hom :: obj -> obj -> Type) (one :: obj) where
    MkTerminal ::
        forall {obj} {hom :: obj -> obj -> Type} {one :: obj}.
        (GenCat hom, CatObj hom one) =>
        (forall (x :: obj). (CatObj hom x) => TerminalMor hom x one) ->
        Terminal hom one

-- | Any two terminal objects in @hom@ are uniquely isomorphic.
terminalUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {t1 :: obj} {t2 :: obj}.
    Terminal hom t1 ->
    Terminal hom t2 ->
    GenCatIso hom t1 t2
terminalUnique (MkTerminal m1) (MkTerminal m2) =
    case m2 @t1 of
        MkTerminalMor (Reveal f Refl) _ -> case m1 @t2 of
            MkTerminalMor (Reveal g Refl) _ -> case m1 @t1 of
                MkTerminalMor _ uniq1 -> case m2 @t2 of
                    MkTerminalMor _ uniq2 -> case idSpec @_ @hom @t1 of
                        Reveal id1 Refl -> case idSpec @_ @hom @t2 of
                            Reveal id2 Refl -> case compSpec @_ @hom g f of
                                Reveal gf Refl -> case compSpec @_ @hom f g of
                                    Reveal fg Refl ->
                                        MkGenCatIso
                                            ( Pair
                                                f
                                                ( Pair
                                                    g
                                                    ( MkIsGenCatIso
                                                        (uniq1 gf ~== eqSym (uniq1 id1))
                                                        (uniq2 fg ~== eqSym (uniq2 id2))
                                                    )
                                                )
                                            )

-- ---------------------------------------------------------------------------
-- Binary products and coproducts
-- ---------------------------------------------------------------------------

-- | Universal mediating morphism @<f, g> : x -> p@ into a binary product.
data ProductMediator
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (p :: obj)
    (pi1 :: hom p a)
    (pi2 :: hom p b)
    (x :: obj)
    (f :: hom x a)
    (g :: hom x b)
    where
    MkProductMediator ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p :: obj}
               {pi1 :: hom p a} {pi2 :: hom p b} {x :: obj} {f :: hom x a} {g :: hom x b}
               (u :: hom x p).
        Inspect u ->
        EqMor hom x a (CompMor hom x p a pi1 u) f ->
        EqMor hom x b (CompMor hom x p b pi2 u) g ->
        ( foreach (v :: hom x p) ->
          EqMor hom x a (CompMor hom x p a pi1 v) f ->
          EqMor hom x b (CompMor hom x p b pi2 v) g ->
          EqMor hom x p v u
        ) ->
        ProductMediator hom a b p pi1 pi2 x f g

-- | A binary product @(p, pi1, pi2)@ of objects @a@ and @b@ in @hom@.
data BinProduct
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (p :: obj)
    (pi1 :: hom p a)
    (pi2 :: hom p b)
    where
    MkBinProduct ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p :: obj}
               {pi1 :: hom p a} {pi2 :: hom p b}.
        (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom p) =>
        Inspect pi1 ->
        Inspect pi2 ->
        ( forall (x :: obj).
          (CatObj hom x) =>
          foreach (f :: hom x a) ->
          foreach (g :: hom x b) ->
          ProductMediator hom a b p pi1 pi2 x f g
        ) ->
        BinProduct hom a b p pi1 pi2

-- | Extensionality into a binary product: two morphisms with equal projections are equal.
productEq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p :: obj}
           {pi1 :: hom p a} {pi2 :: hom p b} {x :: obj}.
    (CatObj hom x) =>
    BinProduct hom a b p pi1 pi2 ->
    foreach (u :: hom x p) ->
    foreach (v :: hom x p) ->
    EqMor hom x a (CompMor hom x p a pi1 u) (CompMor hom x p a pi1 v) ->
    EqMor hom x b (CompMor hom x p b pi2 u) (CompMor hom x p b pi2 v) ->
    EqMor hom x p u v
productEq (MkBinProduct (Reveal p1 Refl) (Reveal p2 Refl) univ) u v eq1 eq2 =
    case compSpec @_ @hom p1 v of
        Reveal p1v Refl -> case compSpec @_ @hom p2 v of
            Reveal p2v Refl -> case univ @x p1v p2v of
                MkProductMediator _ _ _ uniq ->
                    uniq u eq1 eq2 ~== eqSym (uniq v eqRefl eqRefl)

productSelfUniq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p :: obj}
           {pi1 :: hom p a} {pi2 :: hom p b}.
    BinProduct hom a b p pi1 pi2 ->
    foreach (h :: hom p p) ->
    EqMor hom p a (CompMor hom p p a pi1 h) pi1 ->
    EqMor hom p b (CompMor hom p p b pi2 h) pi2 ->
    EqMor hom p p h (IdMor hom p)
productSelfUniq prod@(MkBinProduct (Reveal p1 Refl) (Reveal p2 Refl) _) h eq1 eq2 =
    case idSpec @_ @hom @p of
        Reveal idP Refl ->
            productEq prod h idP (eq1 ~== eqSym (idRightE p1)) (eq2 ~== eqSym (idRightE p2))

-- | Any two binary products of @a@ and @b@ are uniquely isomorphic.
productUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p1 :: obj} {p2 :: obj}
           {pi1 :: hom p1 a} {pi2 :: hom p1 b} {q1 :: hom p2 a} {q2 :: hom p2 b}.
    BinProduct hom a b p1 pi1 pi2 ->
    BinProduct hom a b p2 q1 q2 ->
    GenCatIso hom p1 p2
productUnique prod1@(MkBinProduct (Reveal p1 Refl) (Reveal p2 Refl) u1) prod2@(MkBinProduct (Reveal qa Refl) (Reveal qb Refl) u2) =
    case u2 @p1 p1 p2 of
        MkProductMediator (Reveal to Refl) to1 to2 _ -> case u1 @p2 qa qb of
            MkProductMediator (Reveal from Refl) from1 from2 _ -> case compSpec @_ @hom from to of
                Reveal ft Refl -> case compSpec @_ @hom to from of
                    Reveal tf Refl ->
                        MkGenCatIso
                            ( Pair
                                to
                                ( Pair
                                    from
                                    ( MkIsGenCatIso
                                        ( productSelfUniq
                                            prod1
                                            ft
                                            (compStepL p1 from to qa p1 from1 to1)
                                            (compStepL p2 from to qb p2 from2 to2)
                                        )
                                        ( productSelfUniq
                                            prod2
                                            tf
                                            (compStepL qa to from p1 qa to1 from1)
                                            (compStepL qb to from p2 qb to2 from2)
                                        )
                                    )
                                )
                            )

-- | Symmetry of binary products: swapping projections yields a product of @b@ and @a@.
productSym ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p :: obj}
           {pi1 :: hom p a} {pi2 :: hom p b}.
    BinProduct hom a b p pi1 pi2 ->
    BinProduct hom b a p pi2 pi1
productSym (MkBinProduct rp1 rp2 univ) =
    MkBinProduct
        rp2
        rp1
        ( \ @x g f -> case univ @x f g of
            MkProductMediator ru eq1 eq2 uniq ->
                MkProductMediator ru eq2 eq1 (\v e2 e1 -> uniq v e1 e2)
        )

-- | Canonical isomorphism @a x b ~= b x a@ between symmetric binary products.
productSymIso ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p1 :: obj} {p2 :: obj}
           {pi1 :: hom p1 a} {pi2 :: hom p1 b} {q1 :: hom p2 b} {q2 :: hom p2 a}.
    BinProduct hom a b p1 pi1 pi2 ->
    BinProduct hom b a p2 q1 q2 ->
    GenCatIso hom p1 p2
productSymIso p1 p2 = productUnique (productSym p1) p2

productAssocLeftInv ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {ab :: obj} {bc :: obj} {ab_c :: obj} {a_bc :: obj}
           {pA :: hom ab a} {pB :: hom ab b}
           {qB :: hom bc b} {qC :: hom bc c}
           {lAB :: hom ab_c ab} {lC :: hom ab_c c}
           {rA :: hom a_bc a} {rBC :: hom a_bc bc}.
    BinProduct hom a b ab pA pB ->
    BinProduct hom b c bc qB qC ->
    BinProduct hom ab c ab_c lAB lC ->
    BinProduct hom a bc a_bc rA rBC ->
    foreach (toBC :: hom ab_c bc) ->
    foreach (to :: hom ab_c a_bc) ->
    foreach (fromAB :: hom a_bc ab) ->
    foreach (from :: hom a_bc ab_c) ->
    EqMor hom ab_c b (CompMor hom ab_c bc b qB toBC) (CompMor hom ab_c ab b pB lAB) ->
    EqMor hom ab_c c (CompMor hom ab_c bc c qC toBC) lC ->
    EqMor hom ab_c a (CompMor hom ab_c a_bc a rA to) (CompMor hom ab_c ab a pA lAB) ->
    EqMor hom ab_c bc (CompMor hom ab_c a_bc bc rBC to) toBC ->
    EqMor hom a_bc a (CompMor hom a_bc ab a pA fromAB) rA ->
    EqMor hom a_bc b (CompMor hom a_bc ab b pB fromAB) (CompMor hom a_bc bc b qB rBC) ->
    EqMor hom a_bc ab (CompMor hom a_bc ab_c ab lAB from) fromAB ->
    EqMor hom a_bc c (CompMor hom a_bc ab_c c lC from) (CompMor hom a_bc bc c qC rBC) ->
    EqMor hom ab_c ab_c (CompMor hom ab_c a_bc ab_c from to) (IdMor hom ab_c)
productAssocLeftInv
    prodAB@(MkBinProduct (Reveal pa Refl) (Reveal pb Refl) _)
    (MkBinProduct (Reveal qb Refl) (Reveal qc Refl) _)
    prodL@(MkBinProduct (Reveal lab Refl) (Reveal lc Refl) _)
    (MkBinProduct (Reveal ra Refl) (Reveal rbc Refl) _)
    toBC
    to
    fromAB
    from
    toBC1
    toBC2
    to1
    to2
    fromAB1
    fromAB2
    from1
    from2 =
        case compSpec @_ @hom from to of
            Reveal ft Refl -> case compSpec @_ @hom lab ft of
                Reveal labFt Refl -> case compSpec @_ @hom lab from of
                    Reveal labFrom Refl -> case compSpec @_ @hom fromAB to of
                        Reveal fromABTo Refl -> case compSpec @_ @hom pa lab of
                            Reveal paLab Refl -> case compSpec @_ @hom pb lab of
                                Reveal pbLab Refl -> case compSpec @_ @hom qb rbc of
                                    Reveal qbRbc Refl -> case compSpec @_ @hom qc rbc of
                                        Reveal qcRbc Refl ->
                                            let eqLabFt :: EqMor hom ab_c ab labFt fromABTo
                                                eqLabFt = eqSym (compAssocE lab from to) ~== compCongL labFrom fromAB to from1
                                             in productSelfUniq
                                                    prodL
                                                    ft
                                                    ( productEq
                                                        prodAB
                                                        labFt
                                                        lab
                                                        ( compCongR pa labFt fromABTo eqLabFt
                                                            ~== compStepL pa fromAB to ra paLab fromAB1 to1
                                                        )
                                                        ( compCongR pb labFt fromABTo eqLabFt
                                                            ~== compStepL pb fromAB to qbRbc pbLab fromAB2 (compStepR qb rbc to toBC pbLab to2 toBC1)
                                                        )
                                                    )
                                                    (compStepL lc from to qcRbc lc from2 (compStepR qc rbc to toBC lc to2 toBC2))

productAssocRightInv ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {ab :: obj} {bc :: obj} {ab_c :: obj} {a_bc :: obj}
           {pA :: hom ab a} {pB :: hom ab b}
           {qB :: hom bc b} {qC :: hom bc c}
           {lAB :: hom ab_c ab} {lC :: hom ab_c c}
           {rA :: hom a_bc a} {rBC :: hom a_bc bc}.
    BinProduct hom a b ab pA pB ->
    BinProduct hom b c bc qB qC ->
    BinProduct hom ab c ab_c lAB lC ->
    BinProduct hom a bc a_bc rA rBC ->
    foreach (toBC :: hom ab_c bc) ->
    foreach (to :: hom ab_c a_bc) ->
    foreach (fromAB :: hom a_bc ab) ->
    foreach (from :: hom a_bc ab_c) ->
    EqMor hom ab_c b (CompMor hom ab_c bc b qB toBC) (CompMor hom ab_c ab b pB lAB) ->
    EqMor hom ab_c c (CompMor hom ab_c bc c qC toBC) lC ->
    EqMor hom ab_c a (CompMor hom ab_c a_bc a rA to) (CompMor hom ab_c ab a pA lAB) ->
    EqMor hom ab_c bc (CompMor hom ab_c a_bc bc rBC to) toBC ->
    EqMor hom a_bc a (CompMor hom a_bc ab a pA fromAB) rA ->
    EqMor hom a_bc b (CompMor hom a_bc ab b pB fromAB) (CompMor hom a_bc bc b qB rBC) ->
    EqMor hom a_bc ab (CompMor hom a_bc ab_c ab lAB from) fromAB ->
    EqMor hom a_bc c (CompMor hom a_bc ab_c c lC from) (CompMor hom a_bc bc c qC rBC) ->
    EqMor hom a_bc a_bc (CompMor hom a_bc ab_c a_bc to from) (IdMor hom a_bc)
productAssocRightInv
    (MkBinProduct (Reveal pa Refl) (Reveal pb Refl) _)
    prodBC@(MkBinProduct (Reveal qb Refl) (Reveal qc Refl) _)
    (MkBinProduct (Reveal lab Refl) (Reveal lc Refl) _)
    prodR@(MkBinProduct (Reveal ra Refl) (Reveal rbc Refl) _)
    toBC
    to
    fromAB
    from
    toBC1
    toBC2
    to1
    to2
    fromAB1
    fromAB2
    from1
    from2 =
        case compSpec @_ @hom to from of
            Reveal tf Refl -> case compSpec @_ @hom rbc tf of
                Reveal rbcTf Refl -> case compSpec @_ @hom rbc to of
                    Reveal rbcTo Refl -> case compSpec @_ @hom toBC from of
                        Reveal toBCFrom Refl -> case compSpec @_ @hom pa lab of
                            Reveal paLab Refl -> case compSpec @_ @hom pb lab of
                                Reveal pbLab Refl -> case compSpec @_ @hom qb rbc of
                                    Reveal qbRbc Refl -> case compSpec @_ @hom qc rbc of
                                        Reveal qcRbc Refl ->
                                            let eqRbcTf :: EqMor hom a_bc bc rbcTf toBCFrom
                                                eqRbcTf = eqSym (compAssocE rbc to from) ~== compCongL rbcTo toBC from to2
                                             in productSelfUniq
                                                    prodR
                                                    tf
                                                    (compStepL ra to from paLab ra to1 (compStepR pa lab from fromAB ra from1 fromAB1))
                                                    ( productEq
                                                        prodBC
                                                        rbcTf
                                                        rbc
                                                        ( compCongR qb rbcTf toBCFrom eqRbcTf
                                                            ~== compStepL qb toBC from pbLab qbRbc toBC1 (compStepR pb lab from fromAB qbRbc from1 fromAB2)
                                                        )
                                                        ( compCongR qc rbcTf toBCFrom eqRbcTf
                                                            ~== compStepL qc toBC from lc qcRbc toBC2 from2
                                                        )
                                                    )

-- | Canonical associativity isomorphism @(a x b) x c ~= a x (b x c)@ of binary products.
productAssocIso ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {ab :: obj} {bc :: obj} {ab_c :: obj} {a_bc :: obj}
           {pA :: hom ab a} {pB :: hom ab b}
           {qB :: hom bc b} {qC :: hom bc c}
           {lAB :: hom ab_c ab} {lC :: hom ab_c c}
           {rA :: hom a_bc a} {rBC :: hom a_bc bc}.
    BinProduct hom a b ab pA pB ->
    BinProduct hom b c bc qB qC ->
    BinProduct hom ab c ab_c lAB lC ->
    BinProduct hom a bc a_bc rA rBC ->
    GenCatIso hom ab_c a_bc
productAssocIso
    prodAB@(MkBinProduct (Reveal pa Refl) (Reveal pb Refl) uAB)
    prodBC@(MkBinProduct (Reveal qb Refl) (Reveal qc Refl) uBC)
    prodL@(MkBinProduct (Reveal lab Refl) (Reveal lc Refl) uL)
    prodR@(MkBinProduct (Reveal ra Refl) (Reveal rbc Refl) uR) =
        case compSpec @_ @hom pa lab of
            Reveal paLab Refl -> case compSpec @_ @hom pb lab of
                Reveal pbLab Refl -> case uBC @ab_c pbLab lc of
                    MkProductMediator (Reveal toBC Refl) toBC1 toBC2 _ -> case uR @ab_c paLab toBC of
                        MkProductMediator (Reveal to Refl) to1 to2 _ -> case compSpec @_ @hom qb rbc of
                            Reveal qbRbc Refl -> case compSpec @_ @hom qc rbc of
                                Reveal qcRbc Refl -> case uAB @a_bc ra qbRbc of
                                    MkProductMediator (Reveal fromAB Refl) fromAB1 fromAB2 _ -> case uL @a_bc fromAB qcRbc of
                                        MkProductMediator (Reveal from Refl) from1 from2 _ ->
                                            MkGenCatIso
                                                ( Pair
                                                    to
                                                    ( Pair
                                                        from
                                                        ( MkIsGenCatIso
                                                            (productAssocLeftInv prodAB prodBC prodL prodR toBC to fromAB from toBC1 toBC2 to1 to2 fromAB1 fromAB2 from1 from2)
                                                            (productAssocRightInv prodAB prodBC prodL prodR toBC to fromAB from toBC1 toBC2 to1 to2 fromAB1 fromAB2 from1 from2)
                                                        )
                                                    )
                                                )

-- | Universal mediating morphism @[f, g] : c -> x@ out of a binary coproduct.
data CoproductMediator
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (c :: obj)
    (inl :: hom a c)
    (inr :: hom b c)
    (x :: obj)
    (f :: hom a x)
    (g :: hom b x)
    where
    MkCoproductMediator ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
               {inl :: hom a c} {inr :: hom b c} {x :: obj} {f :: hom a x} {g :: hom b x}
               (u :: hom c x).
        Inspect u ->
        EqMor hom a x (CompMor hom a c x u inl) f ->
        EqMor hom b x (CompMor hom b c x u inr) g ->
        ( foreach (v :: hom c x) ->
          EqMor hom a x (CompMor hom a c x v inl) f ->
          EqMor hom b x (CompMor hom b c x v inr) g ->
          EqMor hom c x v u
        ) ->
        CoproductMediator hom a b c inl inr x f g

-- | A binary coproduct @(c, inl, inr)@ of objects @a@ and @b@ in @hom@.
data BinCoproduct
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (c :: obj)
    (inl :: hom a c)
    (inr :: hom b c)
    where
    MkBinCoproduct ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
               {inl :: hom a c} {inr :: hom b c}.
        (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c) =>
        Inspect inl ->
        Inspect inr ->
        ( forall (x :: obj).
          (CatObj hom x) =>
          foreach (f :: hom a x) ->
          foreach (g :: hom b x) ->
          CoproductMediator hom a b c inl inr x f g
        ) ->
        BinCoproduct hom a b c inl inr

-- | Extensionality out of a binary coproduct: two morphisms agreeing on both injections are equal.
coproductEq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {inl :: hom a c} {inr :: hom b c} {x :: obj}.
    (CatObj hom x) =>
    BinCoproduct hom a b c inl inr ->
    foreach (u :: hom c x) ->
    foreach (v :: hom c x) ->
    EqMor hom a x (CompMor hom a c x u inl) (CompMor hom a c x v inl) ->
    EqMor hom b x (CompMor hom b c x u inr) (CompMor hom b c x v inr) ->
    EqMor hom c x u v
coproductEq (MkBinCoproduct (Reveal i1 Refl) (Reveal i2 Refl) univ) u v eq1 eq2 =
    case compSpec @_ @hom v i1 of
        Reveal vi1 Refl -> case compSpec @_ @hom v i2 of
            Reveal vi2 Refl -> case univ @x vi1 vi2 of
                MkCoproductMediator _ _ _ uniq ->
                    uniq u eq1 eq2 ~== eqSym (uniq v eqRefl eqRefl)

coproductSelfUniq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {inl :: hom a c} {inr :: hom b c}.
    BinCoproduct hom a b c inl inr ->
    foreach (h :: hom c c) ->
    EqMor hom a c (CompMor hom a c c h inl) inl ->
    EqMor hom b c (CompMor hom b c c h inr) inr ->
    EqMor hom c c h (IdMor hom c)
coproductSelfUniq cop@(MkBinCoproduct (Reveal i1 Refl) (Reveal i2 Refl) _) h eq1 eq2 =
    case idSpec @_ @hom @c of
        Reveal idC Refl ->
            coproductEq cop h idC (eq1 ~== eqSym (idLeftE i1)) (eq2 ~== eqSym (idLeftE i2))

-- | Any two binary coproducts of @a@ and @b@ are uniquely isomorphic.
coproductUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c1 :: obj} {c2 :: obj}
           {inl1 :: hom a c1} {inr1 :: hom b c1} {inl2 :: hom a c2} {inr2 :: hom b c2}.
    BinCoproduct hom a b c1 inl1 inr1 ->
    BinCoproduct hom a b c2 inl2 inr2 ->
    GenCatIso hom c1 c2
coproductUnique cop1@(MkBinCoproduct (Reveal i1 Refl) (Reveal j1 Refl) u1) cop2@(MkBinCoproduct (Reveal i2 Refl) (Reveal j2 Refl) u2) =
    case u1 @c2 i2 j2 of
        MkCoproductMediator (Reveal to Refl) to1 to2 _ -> case u2 @c1 i1 j1 of
            MkCoproductMediator (Reveal from Refl) from1 from2 _ -> case compSpec @_ @hom from to of
                Reveal ft Refl -> case compSpec @_ @hom to from of
                    Reveal tf Refl ->
                        MkGenCatIso
                            ( Pair
                                to
                                ( Pair
                                    from
                                    ( MkIsGenCatIso
                                        ( coproductSelfUniq
                                            cop1
                                            ft
                                            (compStepR from to i1 i2 i1 to1 from1)
                                            (compStepR from to j1 j2 j1 to2 from2)
                                        )
                                        ( coproductSelfUniq
                                            cop2
                                            tf
                                            (compStepR to from i2 i1 i2 from1 to1)
                                            (compStepR to from j2 j1 j2 from2 to2)
                                        )
                                    )
                                )
                            )

-- | Symmetry of binary coproducts: swapping injections yields a coproduct of @b@ and @a@.
coproductSym ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {inl :: hom a c} {inr :: hom b c}.
    BinCoproduct hom a b c inl inr ->
    BinCoproduct hom b a c inr inl
coproductSym (MkBinCoproduct ri1 ri2 univ) =
    MkBinCoproduct
        ri2
        ri1
        ( \ @x g f -> case univ @x f g of
            MkCoproductMediator ru eq1 eq2 uniq ->
                MkCoproductMediator ru eq2 eq1 (\v e2 e1 -> uniq v e1 e2)
        )

-- | Canonical isomorphism @a + b ~= b + a@ between symmetric binary coproducts.
coproductSymIso ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c1 :: obj} {c2 :: obj}
           {inl1 :: hom a c1} {inr1 :: hom b c1} {inl2 :: hom b c2} {inr2 :: hom a c2}.
    BinCoproduct hom a b c1 inl1 inr1 ->
    BinCoproduct hom b a c2 inl2 inr2 ->
    GenCatIso hom c1 c2
coproductSymIso c1 c2 = coproductUnique (coproductSym c1) c2

-- ---------------------------------------------------------------------------
-- Equalizers and coequalizers
-- ---------------------------------------------------------------------------

-- | Universal mediating morphism @u : x -> e@ into an equalizer.
data EqualizerMediator
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (e :: obj)
    (eqMor :: hom e a)
    (x :: obj)
    (h :: hom x a)
    where
    MkEqualizerMediator ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {e :: obj} {eqMor :: hom e a} {x :: obj} {h :: hom x a}
               (u :: hom x e).
        Inspect u ->
        EqMor hom x a (CompMor hom x e a eqMor u) h ->
        ( foreach (v :: hom x e) ->
          EqMor hom x a (CompMor hom x e a eqMor v) h ->
          EqMor hom x e v u
        ) ->
        EqualizerMediator hom a e eqMor x h

-- | An equalizer @(e, eqMor)@ of parallel morphisms @f, g :: hom a b@.
data Equalizer
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (f :: hom a b)
    (g :: hom a b)
    (e :: obj)
    (eqMor :: hom e a)
    where
    MkEqualizer ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b} {e :: obj} {eqMor :: hom e a}.
        (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom e) =>
        Inspect eqMor ->
        EqMor hom e b (CompMor hom e a b f eqMor) (CompMor hom e a b g eqMor) ->
        ( forall (x :: obj).
          (CatObj hom x) =>
          foreach (h :: hom x a) ->
          EqMor hom x b (CompMor hom x a b f h) (CompMor hom x a b g h) ->
          EqualizerMediator hom a e eqMor x h
        ) ->
        Equalizer hom a b f g e eqMor

-- | An equalizer at a fixed carrier object @e@ hiding the syntactic equalizing morphism.
data EqualizerAt
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (f :: hom a b)
    (g :: hom a b)
    (e :: obj)
    where
    MkEqualizerAt ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b} {e :: obj} {eqMor :: hom e a}.
        Equalizer hom a b f g e eqMor ->
        EqualizerAt hom a b f g e

equalizerSelfUniq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b} {e :: obj} {eqMor :: hom e a}.
    Equalizer hom a b f g e eqMor ->
    foreach (h :: hom e e) ->
    EqMor hom e a (CompMor hom e e a eqMor h) eqMor ->
    EqMor hom e e h (IdMor hom e)
equalizerSelfUniq (MkEqualizer (Reveal em Refl) eqFG univ) h eqH =
    case univ @e em eqFG of
        MkEqualizerMediator _ _ uniq -> case idSpec @_ @hom @e of
            Reveal idE Refl -> uniq h eqH ~== eqSym (uniq idE (idRightE em))

-- | Any two equalizers of the same parallel pair @f, g@ are uniquely isomorphic.
equalizerUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b}
           {e1 :: obj} {e2 :: obj} {eq1 :: hom e1 a} {eq2 :: hom e2 a}.
    Equalizer hom a b f g e1 eq1 ->
    Equalizer hom a b f g e2 eq2 ->
    GenCatIso hom e1 e2
equalizerUnique eqObj1@(MkEqualizer (Reveal m1 Refl) fork1 u1) eqObj2@(MkEqualizer (Reveal m2 Refl) fork2 u2) =
    case u2 @e1 m1 fork1 of
        MkEqualizerMediator (Reveal to Refl) toEq _ -> case u1 @e2 m2 fork2 of
            MkEqualizerMediator (Reveal from Refl) fromEq _ -> case compSpec @_ @hom from to of
                Reveal ft Refl -> case compSpec @_ @hom to from of
                    Reveal tf Refl ->
                        MkGenCatIso
                            ( Pair
                                to
                                ( Pair
                                    from
                                    ( MkIsGenCatIso
                                        (equalizerSelfUniq eqObj1 ft (compStepL m1 from to m2 m1 fromEq toEq))
                                        (equalizerSelfUniq eqObj2 tf (compStepL m2 to from m1 m2 toEq fromEq))
                                    )
                                )
                            )

-- | Universal mediating morphism @u : q -> x@ out of a coequalizer.
data CoequalizerMediator
    (hom :: obj -> obj -> Type)
    (b :: obj)
    (q :: obj)
    (coeqMor :: hom b q)
    (x :: obj)
    (h :: hom b x)
    where
    MkCoequalizerMediator ::
        forall {obj} {hom :: obj -> obj -> Type} {b :: obj} {q :: obj} {coeqMor :: hom b q} {x :: obj} {h :: hom b x}
               (u :: hom q x).
        Inspect u ->
        EqMor hom b x (CompMor hom b q x u coeqMor) h ->
        ( foreach (v :: hom q x) ->
          EqMor hom b x (CompMor hom b q x v coeqMor) h ->
          EqMor hom q x v u
        ) ->
        CoequalizerMediator hom b q coeqMor x h

-- | A coequalizer @(q, coeqMor)@ of parallel morphisms @f, g :: hom a b@.
data Coequalizer
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (f :: hom a b)
    (g :: hom a b)
    (q :: obj)
    (coeqMor :: hom b q)
    where
    MkCoequalizer ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b} {q :: obj} {coeqMor :: hom b q}.
        (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom q) =>
        Inspect coeqMor ->
        EqMor hom a q (CompMor hom a b q coeqMor f) (CompMor hom a b q coeqMor g) ->
        ( forall (x :: obj).
          (CatObj hom x) =>
          foreach (h :: hom b x) ->
          EqMor hom a x (CompMor hom a b x h f) (CompMor hom a b x h g) ->
          CoequalizerMediator hom b q coeqMor x h
        ) ->
        Coequalizer hom a b f g q coeqMor

coequalizerSelfUniq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b} {q :: obj} {coeqMor :: hom b q}.
    Coequalizer hom a b f g q coeqMor ->
    foreach (h :: hom q q) ->
    EqMor hom b q (CompMor hom b q q h coeqMor) coeqMor ->
    EqMor hom q q h (IdMor hom q)
coequalizerSelfUniq (MkCoequalizer (Reveal cm Refl) coeqFG univ) h eqH =
    case univ @q cm coeqFG of
        MkCoequalizerMediator _ _ uniq -> case idSpec @_ @hom @q of
            Reveal idQ Refl -> uniq h eqH ~== eqSym (uniq idQ (idLeftE cm))

-- | Any two coequalizers of the same parallel pair @f, g@ are uniquely isomorphic.
coequalizerUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b}
           {q1 :: obj} {q2 :: obj} {cq1 :: hom b q1} {cq2 :: hom b q2}.
    Coequalizer hom a b f g q1 cq1 ->
    Coequalizer hom a b f g q2 cq2 ->
    GenCatIso hom q1 q2
coequalizerUnique coeq1@(MkCoequalizer (Reveal c1 Refl) fork1 u1) coeq2@(MkCoequalizer (Reveal c2 Refl) fork2 u2) =
    case u1 @q2 c2 fork2 of
        MkCoequalizerMediator (Reveal to Refl) toEq _ -> case u2 @q1 c1 fork1 of
            MkCoequalizerMediator (Reveal from Refl) fromEq _ -> case compSpec @_ @hom from to of
                Reveal ft Refl -> case compSpec @_ @hom to from of
                    Reveal tf Refl ->
                        MkGenCatIso
                            ( Pair
                                to
                                ( Pair
                                    from
                                    ( MkIsGenCatIso
                                        (coequalizerSelfUniq coeq1 ft (compStepR from to c1 c2 c1 toEq fromEq))
                                        (coequalizerSelfUniq coeq2 tf (compStepR to from c2 c1 c2 fromEq toEq))
                                    )
                                )
                            )

-- ---------------------------------------------------------------------------
-- Pullbacks, pushouts, and the pullback pasting lemma
-- ---------------------------------------------------------------------------

-- | Universal mediating morphism @u : x -> p@ into a pullback square.
data PullbackMediator
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (p :: obj)
    (p1 :: hom p a)
    (p2 :: hom p b)
    (x :: obj)
    (h1 :: hom x a)
    (h2 :: hom x b)
    where
    MkPullbackMediator ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p :: obj}
               {p1 :: hom p a} {p2 :: hom p b} {x :: obj} {h1 :: hom x a} {h2 :: hom x b}
               (u :: hom x p).
        Inspect u ->
        EqMor hom x a (CompMor hom x p a p1 u) h1 ->
        EqMor hom x b (CompMor hom x p b p2 u) h2 ->
        ( foreach (v :: hom x p) ->
          EqMor hom x a (CompMor hom x p a p1 v) h1 ->
          EqMor hom x b (CompMor hom x p b p2 v) h2 ->
          EqMor hom x p v u
        ) ->
        PullbackMediator hom a b p p1 p2 x h1 h2

-- | A pullback square @(p, p1, p2)@ of a cospan @a --f--> c <--g-- b@.
data Pullback
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (c :: obj)
    (f :: hom a c)
    (g :: hom b c)
    (p :: obj)
    (p1 :: hom p a)
    (p2 :: hom p b)
    where
    MkPullback ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
               {f :: hom a c} {g :: hom b c} {p :: obj} {p1 :: hom p a} {p2 :: hom p b}.
        (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom p) =>
        Inspect p1 ->
        Inspect p2 ->
        EqMor hom p c (CompMor hom p a c f p1) (CompMor hom p b c g p2) ->
        ( forall (x :: obj).
          (CatObj hom x) =>
          foreach (h1 :: hom x a) ->
          foreach (h2 :: hom x b) ->
          EqMor hom x c (CompMor hom x a c f h1) (CompMor hom x b c g h2) ->
          PullbackMediator hom a b p p1 p2 x h1 h2
        ) ->
        Pullback hom a b c f g p p1 p2

-- | A pullback at a fixed carrier object @p@ hiding the syntactic projection morphisms.
data PullbackAt
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (c :: obj)
    (f :: hom a c)
    (g :: hom b c)
    (p :: obj)
    where
    MkPullbackAt ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
               {f :: hom a c} {g :: hom b c} {p :: obj} {p1 :: hom p a} {p2 :: hom p b}.
        Pullback hom a b c f g p p1 p2 ->
        PullbackAt hom a b c f g p

pullbackSelfUniq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {f :: hom a c} {g :: hom b c} {p :: obj} {p1 :: hom p a} {p2 :: hom p b}.
    Pullback hom a b c f g p p1 p2 ->
    foreach (h :: hom p p) ->
    EqMor hom p a (CompMor hom p p a p1 h) p1 ->
    EqMor hom p b (CompMor hom p p b p2 h) p2 ->
    EqMor hom p p h (IdMor hom p)
pullbackSelfUniq (MkPullback (Reveal mp1 Refl) (Reveal mp2 Refl) sq univ) h eq1 eq2 =
    case univ @p mp1 mp2 sq of
        MkPullbackMediator _ _ _ uniq -> case idSpec @_ @hom @p of
            Reveal idP Refl -> uniq h eq1 eq2 ~== eqSym (uniq idP (idRightE mp1) (idRightE mp2))

-- | Any two pullbacks of the same cospan @a --f--> c <--g-- b@ are uniquely isomorphic.
pullbackUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {f :: hom a c} {g :: hom b c}
           {p :: obj} {p1 :: hom p a} {p2 :: hom p b}
           {q :: obj} {q1 :: hom q a} {q2 :: hom q b}.
    Pullback hom a b c f g p p1 p2 ->
    Pullback hom a b c f g q q1 q2 ->
    GenCatIso hom p q
pullbackUnique pb1@(MkPullback (Reveal mp1 Refl) (Reveal mp2 Refl) sq1 u1) pb2@(MkPullback (Reveal mq1 Refl) (Reveal mq2 Refl) sq2 u2) =
    case u2 @p mp1 mp2 sq1 of
        MkPullbackMediator (Reveal to Refl) to1 to2 _ -> case u1 @q mq1 mq2 sq2 of
            MkPullbackMediator (Reveal from Refl) from1 from2 _ -> case compSpec @_ @hom from to of
                Reveal ft Refl -> case compSpec @_ @hom to from of
                    Reveal tf Refl ->
                        MkGenCatIso
                            ( Pair
                                to
                                ( Pair
                                    from
                                    ( MkIsGenCatIso
                                        ( pullbackSelfUniq
                                            pb1
                                            ft
                                            (compStepL mp1 from to mq1 mp1 from1 to1)
                                            (compStepL mp2 from to mq2 mp2 from2 to2)
                                        )
                                        ( pullbackSelfUniq
                                            pb2
                                            tf
                                            (compStepL mq1 to from mp1 mq1 to1 from1)
                                            (compStepL mq2 to from mp2 mq2 to2 from2)
                                        )
                                    )
                                )
                            )

pastingOuterSquare ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj} {e :: obj} {f :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d, CatObj hom e, CatObj hom f) =>
    foreach (f0 :: hom d e) ->
    foreach (g0 :: hom e f) ->
    foreach (p :: hom a d) ->
    foreach (q :: hom b e) ->
    foreach (r :: hom c f) ->
    foreach (u :: hom a b) ->
    foreach (v :: hom b c) ->
    EqMor hom a e (CompMor hom a d e f0 p) (CompMor hom a b e q u) ->
    EqMor hom b f (CompMor hom b e f g0 q) (CompMor hom b c f r v) ->
    EqMor
        hom
        a
        f
        (CompMor hom a d f (CompMor hom d e f g0 f0) p)
        (CompMor hom a c f r (CompMor hom a b c v u))
pastingOuterSquare f0 g0 p q r u v sqL sqR =
    case compSpec @_ @hom f0 p of
        Reveal f0p Refl -> case compSpec @_ @hom q u of
            Reveal qu Refl -> case compSpec @_ @hom g0 q of
                Reveal g0q Refl -> case compSpec @_ @hom r v of
                    Reveal rv Refl ->
                        compAssocE g0 f0 p
                            ~== compCongR g0 f0p qu sqL
                            ~== eqSym (compAssocE g0 q u)
                            ~== compCongL g0q rv u sqR
                            ~== compAssocE r v u

-- | Extensionality into a pullback: two morphisms agreeing on both projections are equal.
pullbackEq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {p :: obj} {p1 :: hom p a} {p2 :: hom p b} {x :: obj}.
    (CatObj hom x) =>
    foreach (f :: hom a c) ->
    foreach (g :: hom b c) ->
    Pullback hom a b c f g p p1 p2 ->
    foreach (u :: hom x p) ->
    foreach (v :: hom x p) ->
    EqMor hom x a (CompMor hom x p a p1 u) (CompMor hom x p a p1 v) ->
    EqMor hom x b (CompMor hom x p b p2 u) (CompMor hom x p b p2 v) ->
    EqMor hom x p u v
pullbackEq f g (MkPullback (Reveal mp1 Refl) (Reveal mp2 Refl) sq univ) u v eq1 eq2 =
    case compSpec @_ @hom mp1 v of
        Reveal p1v Refl -> case compSpec @_ @hom mp2 v of
            Reveal p2v Refl -> case compSpec @_ @hom f mp1 of
                Reveal fp1 Refl -> case compSpec @_ @hom g mp2 of
                    Reveal gp2 Refl ->
                        case univ @x p1v p2v (eqSym (compAssocE f mp1 v) ~== compCongL fp1 gp2 v sq ~== compAssocE g mp2 v) of
                            MkPullbackMediator _ _ _ uniq ->
                                uniq u eq1 eq2 ~== eqSym (uniq v eqRefl eqRefl)

pastingForwardMed ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj} {e :: obj} {f :: obj} {x :: obj}
           {p :: hom a d} {q :: hom b e} {u :: hom a b} {v :: hom b c}.
    (CatObj hom x) =>
    foreach (f0 :: hom d e) ->
    foreach (g0 :: hom e f) ->
    foreach (r :: hom c f) ->
    Pullback hom d b e f0 q a p u ->
    Pullback hom e c f g0 r b q v ->
    foreach (h1 :: hom x d) ->
    foreach (h2 :: hom x c) ->
    EqMor hom x f (CompMor hom x d f (CompMor hom d e f g0 f0) h1) (CompMor hom x c f r h2) ->
    PullbackMediator hom d c a p (CompMor hom a b c v u) x h1 h2
pastingForwardMed f0 g0 _ (MkPullback (Reveal mp Refl) (Reveal mu Refl) sqL univL) (MkPullback (Reveal mq Refl) (Reveal mv Refl) _ univR) h1 h2 outerEq =
    case compSpec @_ @hom f0 h1 of
        Reveal f0h1 Refl ->
            case univR @x f0h1 h2 (eqSym (compAssocE g0 f0 h1) ~== outerEq) of
                MkPullbackMediator (Reveal kB Refl) eqKB1 eqKB2 uniqR ->
                    case univL @x h1 kB (eqSym eqKB1) of
                        MkPullbackMediator (Reveal kA Refl) eqKA1 eqKA2 uniqL ->
                            MkPullbackMediator
                                (Reveal kA Refl)
                                eqKA1
                                (compStepR mv mu kA kB h2 eqKA2 eqKB2)
                                ( \w eqW1 eqW2 ->
                                    case compSpec @_ @hom mu w of
                                        Reveal muW Refl -> case compSpec @_ @hom f0 mp of
                                            Reveal f0mp Refl -> case compSpec @_ @hom mp w of
                                                Reveal mpW Refl ->
                                                    uniqL
                                                        w
                                                        eqW1
                                                        ( uniqR
                                                            muW
                                                            (compStepL mq mu w f0mp f0h1 (eqSym sqL) (compAssocE f0 mp w ~== compCongR f0 mpW h1 eqW1))
                                                            (eqSym (compAssocE mv mu w) ~== eqW2)
                                                        )
                                )

-- | Forward pullback pasting lemma: if both the right square @(b, q, v)@ and
-- the left square @(a, p, u)@ are pullbacks, then the pasted outer rectangle
-- @(a, p, v . u)@ is a pullback of @(g . f, r)@.
pullbackPasting ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj} {e :: obj} {f :: obj}
           {p :: hom a d} {q :: hom b e} {u :: hom a b} {v :: hom b c}.
    foreach (f0 :: hom d e) ->
    foreach (g0 :: hom e f) ->
    foreach (r :: hom c f) ->
    Pullback hom d b e f0 q a p u ->
    Pullback hom e c f g0 r b q v ->
    Pullback hom d c f (CompMor hom d e f g0 f0) r a p (CompMor hom a b c v u)
pullbackPasting f0 g0 r pbL@(MkPullback (Reveal mp Refl) (Reveal mu Refl) sqL _) pbR@(MkPullback (Reveal mq Refl) (Reveal mv Refl) sqR _) =
    case compSpec @_ @hom mv mu of
        Reveal vu Refl ->
            MkPullback
                (Reveal mp Refl)
                (Reveal vu Refl)
                (pastingOuterSquare f0 g0 mp mq r mu mv sqL sqR)
                (\ @_ h1 h2 eq -> pastingForwardMed f0 g0 r pbL pbR h1 h2 eq)

pastingConverseFork ::
    forall {obj} {hom :: obj -> obj -> Type} {b :: obj} {c :: obj} {d :: obj} {e :: obj} {f :: obj} {x :: obj}.
    (GenCat hom, CatObj hom b, CatObj hom c, CatObj hom d, CatObj hom e, CatObj hom f, CatObj hom x) =>
    foreach (f0 :: hom d e) ->
    foreach (g0 :: hom e f) ->
    foreach (q :: hom b e) ->
    foreach (r :: hom c f) ->
    foreach (v :: hom b c) ->
    foreach (h1 :: hom x d) ->
    foreach (h2 :: hom x b) ->
    EqMor hom b f (CompMor hom b e f g0 q) (CompMor hom b c f r v) ->
    EqMor hom x e (CompMor hom x d e f0 h1) (CompMor hom x b e q h2) ->
    EqMor hom x f (CompMor hom x d f (CompMor hom d e f g0 f0) h1) (CompMor hom x c f r (CompMor hom x b c v h2))
pastingConverseFork f0 g0 q r v h1 h2 sqR innerEq =
    case compSpec @_ @hom f0 h1 of
        Reveal f0h1 Refl -> case compSpec @_ @hom q h2 of
            Reveal qh2 Refl -> case compSpec @_ @hom g0 q of
                Reveal g0q Refl -> case compSpec @_ @hom r v of
                    Reveal rv Refl ->
                        compAssocE g0 f0 h1
                            ~== compCongR g0 f0h1 qh2 innerEq
                            ~== eqSym (compAssocE g0 q h2)
                            ~== compCongL g0q rv h2 sqR
                            ~== compAssocE r v h2

pastingConverseMed ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj} {e :: obj} {f :: obj} {x :: obj}
           {p :: hom a d} {q :: hom b e} {v :: hom b c}.
    (CatObj hom x) =>
    foreach (f0 :: hom d e) ->
    foreach (g0 :: hom e f) ->
    foreach (r :: hom c f) ->
    foreach (u :: hom a b) ->
    EqMor hom a e (CompMor hom a d e f0 p) (CompMor hom a b e q u) ->
    Pullback hom e c f g0 r b q v ->
    Pullback hom d c f (CompMor hom d e f g0 f0) r a p (CompMor hom a b c v u) ->
    foreach (h1 :: hom x d) ->
    foreach (h2 :: hom x b) ->
    EqMor hom x e (CompMor hom x d e f0 h1) (CompMor hom x b e q h2) ->
    PullbackMediator hom d b a p u x h1 h2
pastingConverseMed f0 g0 r mu sqL pbR@(MkPullback (Reveal mq Refl) (Reveal mv Refl) sqR _) (MkPullback (Reveal mp Refl) _ _ univO) h1 h2 innerEq =
    case compSpec @_ @hom mv h2 of
        Reveal mvh2 Refl ->
            case univO @x h1 mvh2 (pastingConverseFork f0 g0 mq r mv h1 h2 sqR innerEq) of
                MkPullbackMediator (Reveal kA Refl) eqKA1 eqKA2 uniqO ->
                    case compSpec @_ @hom mu kA of
                        Reveal mukA Refl -> case compSpec @_ @hom f0 mp of
                            Reveal f0mp Refl -> case compSpec @_ @hom mp kA of
                                Reveal mpkA Refl -> case compSpec @_ @hom mq h2 of
                                    Reveal mqh2 Refl ->
                                        MkPullbackMediator
                                            (Reveal kA Refl)
                                            eqKA1
                                            ( pullbackEq
                                                g0
                                                r
                                                pbR
                                                mukA
                                                h2
                                                (compStepL mq mu kA f0mp mqh2 (eqSym sqL) (compAssocE f0 mp kA ~== compCongR f0 mpkA h1 eqKA1 ~== innerEq))
                                                (eqSym (compAssocE mv mu kA) ~== eqKA2)
                                            )
                                            ( \w eqW1 eqW2 ->
                                                uniqO w eqW1 (compStepR mv mu w h2 mvh2 eqW2 eqRefl)
                                            )

-- | Converse pullback pasting lemma: if the right square @(b, q, v)@ and the
-- outer rectangle @(a, p, v . u)@ are pullbacks and the left square commutes,
-- then the left square @(a, p, u)@ is a pullback of @(f, q)@.
pullbackPastingConverse ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj} {e :: obj} {f :: obj}
           {p :: hom a d} {q :: hom b e} {v :: hom b c}.
    foreach (f0 :: hom d e) ->
    foreach (g0 :: hom e f) ->
    foreach (r :: hom c f) ->
    foreach (u :: hom a b) ->
    EqMor hom a e (CompMor hom a d e f0 p) (CompMor hom a b e q u) ->
    Pullback hom e c f g0 r b q v ->
    Pullback hom d c f (CompMor hom d e f g0 f0) r a p (CompMor hom a b c v u) ->
    Pullback hom d b e f0 q a p u
pullbackPastingConverse f0 g0 r mu sqL pbR@(MkPullback _ _ _ _) pbO@(MkPullback rp _ _ _) =
    MkPullback
        rp
        (Reveal mu Refl)
        sqL
        (\ @_ h1 h2 eq -> pastingConverseMed f0 g0 r mu sqL pbR pbO h1 h2 eq)

-- | Universal mediating morphism @u : q -> x@ out of a pushout square.
data PushoutMediator
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (q :: obj)
    (i1 :: hom a q)
    (i2 :: hom b q)
    (x :: obj)
    (h1 :: hom a x)
    (h2 :: hom b x)
    where
    MkPushoutMediator ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {q :: obj}
               {i1 :: hom a q} {i2 :: hom b q} {x :: obj} {h1 :: hom a x} {h2 :: hom b x}
               (u :: hom q x).
        Inspect u ->
        EqMor hom a x (CompMor hom a q x u i1) h1 ->
        EqMor hom b x (CompMor hom b q x u i2) h2 ->
        ( foreach (v :: hom q x) ->
          EqMor hom a x (CompMor hom a q x v i1) h1 ->
          EqMor hom b x (CompMor hom b q x v i2) h2 ->
          EqMor hom q x v u
        ) ->
        PushoutMediator hom a b q i1 i2 x h1 h2

-- | A pushout square @(q, i1, i2)@ of a span @a <--f-- c --g--> b@.
data Pushout
    (hom :: obj -> obj -> Type)
    (a :: obj)
    (b :: obj)
    (c :: obj)
    (f :: hom c a)
    (g :: hom c b)
    (q :: obj)
    (i1 :: hom a q)
    (i2 :: hom b q)
    where
    MkPushout ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
               {f :: hom c a} {g :: hom c b} {q :: obj} {i1 :: hom a q} {i2 :: hom b q}.
        (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom q) =>
        Inspect i1 ->
        Inspect i2 ->
        EqMor hom c q (CompMor hom c a q i1 f) (CompMor hom c b q i2 g) ->
        ( forall (x :: obj).
          (CatObj hom x) =>
          foreach (h1 :: hom a x) ->
          foreach (h2 :: hom b x) ->
          EqMor hom c x (CompMor hom c a x h1 f) (CompMor hom c b x h2 g) ->
          PushoutMediator hom a b q i1 i2 x h1 h2
        ) ->
        Pushout hom a b c f g q i1 i2

pushoutSelfUniq ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {f :: hom c a} {g :: hom c b} {q :: obj} {i1 :: hom a q} {i2 :: hom b q}.
    Pushout hom a b c f g q i1 i2 ->
    foreach (h :: hom q q) ->
    EqMor hom a q (CompMor hom a q q h i1) i1 ->
    EqMor hom b q (CompMor hom b q q h i2) i2 ->
    EqMor hom q q h (IdMor hom q)
pushoutSelfUniq (MkPushout (Reveal mi1 Refl) (Reveal mi2 Refl) sq univ) h eq1 eq2 =
    case univ @q mi1 mi2 sq of
        MkPushoutMediator _ _ _ uniq -> case idSpec @_ @hom @q of
            Reveal idQ Refl -> uniq h eq1 eq2 ~== eqSym (uniq idQ (idLeftE mi1) (idLeftE mi2))

-- | Any two pushouts of the same span @a <--f-- c --g--> b@ are uniquely isomorphic.
pushoutUnique ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}
           {f :: hom c a} {g :: hom c b}
           {q1 :: obj} {i1 :: hom a q1} {i2 :: hom b q1}
           {q2 :: obj} {j1 :: hom a q2} {j2 :: hom b q2}.
    Pushout hom a b c f g q1 i1 i2 ->
    Pushout hom a b c f g q2 j1 j2 ->
    GenCatIso hom q1 q2
pushoutUnique po1@(MkPushout (Reveal mi1 Refl) (Reveal mi2 Refl) sq1 u1) po2@(MkPushout (Reveal mj1 Refl) (Reveal mj2 Refl) sq2 u2) =
    case u1 @q2 mj1 mj2 sq2 of
        MkPushoutMediator (Reveal to Refl) to1 to2 _ -> case u2 @q1 mi1 mi2 sq1 of
            MkPushoutMediator (Reveal from Refl) from1 from2 _ -> case compSpec @_ @hom from to of
                Reveal ft Refl -> case compSpec @_ @hom to from of
                    Reveal tf Refl ->
                        MkGenCatIso
                            ( Pair
                                to
                                ( Pair
                                    from
                                    ( MkIsGenCatIso
                                        ( pushoutSelfUniq
                                            po1
                                            ft
                                            (compStepR from to mi1 mj1 mi1 to1 from1)
                                            (compStepR from to mi2 mj2 mi2 to2 from2)
                                        )
                                        ( pushoutSelfUniq
                                            po2
                                            tf
                                            (compStepR to from mj1 mi1 mj1 from1 to1)
                                            (compStepR to from mj2 mi2 mj2 from2 to2)
                                        )
                                    )
                                )
                            )

-- ---------------------------------------------------------------------------
-- General diagrams, cones, cocones, limits, and colimits
-- ---------------------------------------------------------------------------

-- | Constant diagram functor @Delta_x : J -> C@ sending every object to @x@ and
-- every morphism to @id_x@.
data ConstF (homJ :: objJ -> objJ -> Type) (homC :: objC -> objC -> Type) (x :: objC)

type instance FObj (ConstF homJ homC x) _ = x
type instance FMap (ConstF homJ homC x) homJ homC _ _ _ = IdMor homC x
type instance FunctorExtra (ConstF homJ homC x) homJ homC = (GenCat homJ, GenCat homC, CatObj homC x)

instance (GenCat homJ, GenCat homC, CatObj homC x) => GenFunctor (ConstF homJ homC x) homJ homC where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec _ = idSpec @_ @homC @x
    fMapCong _ _ _ = eqRefl
    fMapId = eqRefl
    fMapComp _ _ = case idSpec @_ @homC @x of
        Reveal ix Refl -> eqSym (idLeftE ix)

-- | Apex object of a cone tagged by @legTag@.
type family ConeApex (legTag :: Type) :: objC

-- | Leg morphism @leg_j : ConeApex legTag -> FObj d j@ of a cone tagged by @legTag@.
type family ConeLeg
    (legTag :: Type)
    (homJ :: objJ -> objJ -> Type)
    (homC :: objC -> objC -> Type)
    (d :: Type)
    (j :: objJ) ::
    homC (ConeApex legTag) (FObj @objJ @objC d j)

-- | A cone with apex @ConeApex legTag@ over a diagram @d : J -> C@.
data Cone
    (homJ :: objJ -> objJ -> Type)
    (homC :: objC -> objC -> Type)
    (d :: Type)
    (legTag :: Type)
    where
    MkCone ::
        forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type} {d :: Type} {legTag :: Type}.
        (GenCat homJ, GenCat homC, GenFunctor d homJ homC, CatObj homC (ConeApex legTag)) =>
        (forall (j :: objJ). (CatObj homJ j) => Inspect (ConeLeg legTag homJ homC d j)) ->
        ( forall (i :: objJ) (j :: objJ).
          (CatObj homJ i, CatObj homJ j) =>
          foreach (k :: homJ i j) ->
          EqMor
            homC
            (ConeApex legTag)
            (FObj @objJ @objC d j)
            (CompMor homC (ConeApex legTag) (FObj @objJ @objC d i) (FObj @objJ @objC d j) (FMap d homJ homC i j k) (ConeLeg legTag homJ homC d i))
            (ConeLeg legTag homJ homC d j)
        ) ->
        Cone homJ homC d legTag

-- | Apex object of a cocone tagged by @legTag@.
type family CoconeApex (legTag :: Type) :: objC

-- | Leg morphism @leg_j : FObj d j -> CoconeApex legTag@ of a cocone tagged by @legTag@.
type family CoconeLeg
    (legTag :: Type)
    (homJ :: objJ -> objJ -> Type)
    (homC :: objC -> objC -> Type)
    (d :: Type)
    (j :: objJ) ::
    homC (FObj @objJ @objC d j) (CoconeApex legTag)

-- | A cocone with apex @CoconeApex legTag@ under a diagram @d : J -> C@.
data Cocone
    (homJ :: objJ -> objJ -> Type)
    (homC :: objC -> objC -> Type)
    (d :: Type)
    (legTag :: Type)
    where
    MkCocone ::
        forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type} {d :: Type} {legTag :: Type}.
        (GenCat homJ, GenCat homC, GenFunctor d homJ homC, CatObj homC (CoconeApex legTag)) =>
        (forall (j :: objJ). (CatObj homJ j) => Inspect (CoconeLeg legTag homJ homC d j)) ->
        ( forall (i :: objJ) (j :: objJ).
          (CatObj homJ i, CatObj homJ j) =>
          foreach (k :: homJ i j) ->
          EqMor
            homC
            (FObj @objJ @objC d i)
            (CoconeApex legTag)
            (CompMor homC (FObj @objJ @objC d i) (FObj @objJ @objC d j) (CoconeApex legTag) (CoconeLeg legTag homJ homC d j) (FMap d homJ homC i j k))
            (CoconeLeg legTag homJ homC d i)
        ) ->
        Cocone homJ homC d legTag

-- | Unique cone morphism @u : ConeApex cTag -> ConeApex limTag@ mediating from cone @cTag@ to @limTag@.
data ConeMediator
    (homJ :: objJ -> objJ -> Type)
    (homC :: objC -> objC -> Type)
    (d :: Type)
    (limTag :: Type)
    (cTag :: Type)
    where
    MkConeMediator ::
        forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type}
               {d :: Type} {limTag :: Type} {cTag :: Type}
               (u :: homC (ConeApex cTag) (ConeApex limTag)).
        Inspect u ->
        ( forall (j :: objJ).
          (CatObj homJ j) =>
          EqMor
            homC
            (ConeApex cTag)
            (FObj @objJ @objC d j)
            (CompMor homC (ConeApex cTag) (ConeApex limTag) (FObj @objJ @objC d j) (ConeLeg limTag homJ homC d j) u)
            (ConeLeg cTag homJ homC d j)
        ) ->
        ( foreach (v :: homC (ConeApex cTag) (ConeApex limTag)) ->
          ( forall (j :: objJ).
            (CatObj homJ j) =>
            EqMor
                homC
                (ConeApex cTag)
                (FObj @objJ @objC d j)
                (CompMor homC (ConeApex cTag) (ConeApex limTag) (FObj @objJ @objC d j) (ConeLeg limTag homJ homC d j) v)
                (ConeLeg cTag homJ homC d j)
          ) ->
          EqMor homC (ConeApex cTag) (ConeApex limTag) v u
        ) ->
        ConeMediator homJ homC d limTag cTag

-- | Proof that a cone @limTag@ is a limit of diagram @d : J -> C@.
data IsLimit
    (homJ :: objJ -> objJ -> Type)
    (homC :: objC -> objC -> Type)
    (d :: Type)
    (limTag :: Type)
    where
    MkIsLimit ::
        forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type}
               {d :: Type} {limTag :: Type}.
        (GenCat homJ, GenCat homC, GenFunctor d homJ homC, CatObj homC (ConeApex limTag)) =>
        Cone homJ homC d limTag ->
        ( forall (cTag :: Type).
          Cone homJ homC d cTag ->
          ConeMediator homJ homC d limTag cTag
        ) ->
        IsLimit homJ homC d limTag

limitSelfUniq ::
    forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type}
           {d :: Type} {limTag :: Type}.
    IsLimit homJ homC d limTag ->
    foreach (h :: homC (ConeApex limTag) (ConeApex limTag)) ->
    ( forall (j :: objJ).
      (CatObj homJ j) =>
      EqMor
        homC
        (ConeApex limTag)
        (FObj @objJ @objC d j)
        (CompMor homC (ConeApex limTag) (ConeApex limTag) (FObj @objJ @objC d j) (ConeLeg limTag homJ homC d j) h)
        (ConeLeg limTag homJ homC d j)
    ) ->
    EqMor homC (ConeApex limTag) (ConeApex limTag) h (IdMor homC (ConeApex limTag))
limitSelfUniq (MkIsLimit cone@(MkCone legC _) univ) h eqH =
    case univ @limTag cone of
        MkConeMediator _ _ uniq -> case idSpec @_ @homC @(ConeApex limTag) of
            Reveal idA Refl ->
                uniq h (\ @j -> eqH @j)
                    ~== eqSym
                        ( uniq
                            idA
                            ( \ @j -> case fObjDict @_ @_ @d @homJ @homC @j of
                                Dict -> case legC @j of
                                    Reveal lj Refl -> idRightE lj
                            )
                        )

-- | Any two limits of the same diagram @d : J -> C@ have uniquely isomorphic apices.
limitUnique ::
    forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type}
           {d :: Type} {t1 :: Type} {t2 :: Type}.
    IsLimit homJ homC d t1 ->
    IsLimit homJ homC d t2 ->
    GenCatIso homC (ConeApex t1) (ConeApex t2)
limitUnique lim1@(MkIsLimit cone1@(MkCone l1C _) u1) lim2@(MkIsLimit cone2@(MkCone l2C _) u2) =
    case u2 @t1 cone1 of
        MkConeMediator (Reveal to Refl) toEq _ -> case u1 @t2 cone2 of
            MkConeMediator (Reveal from Refl) fromEq _ -> case compSpec @_ @homC from to of
                Reveal ft Refl -> case compSpec @_ @homC to from of
                    Reveal tf Refl ->
                        MkGenCatIso
                            ( Pair
                                to
                                ( Pair
                                    from
                                    ( MkIsGenCatIso
                                        ( limitSelfUniq
                                            lim1
                                            ft
                                            ( \ @j -> case fObjDict @_ @_ @d @homJ @homC @j of
                                                Dict -> case l1C @j of
                                                    Reveal l1j Refl -> case l2C @j of
                                                        Reveal l2j Refl -> compStepL l1j from to l2j l1j (fromEq @j) (toEq @j)
                                            )
                                        )
                                        ( limitSelfUniq
                                            lim2
                                            tf
                                            ( \ @j -> case fObjDict @_ @_ @d @homJ @homC @j of
                                                Dict -> case l1C @j of
                                                    Reveal l1j Refl -> case l2C @j of
                                                        Reveal l2j Refl -> compStepL l2j to from l1j l2j (toEq @j) (fromEq @j)
                                            )
                                        )
                                    )
                                )
                            )

-- | Unique cocone morphism @u : CoconeApex colimTag -> CoconeApex cTag@ mediating from @colimTag@ to @cTag@.
data CoconeMediator
    (homJ :: objJ -> objJ -> Type)
    (homC :: objC -> objC -> Type)
    (d :: Type)
    (colimTag :: Type)
    (cTag :: Type)
    where
    MkCoconeMediator ::
        forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type}
               {d :: Type} {colimTag :: Type} {cTag :: Type}
               (u :: homC (CoconeApex colimTag) (CoconeApex cTag)).
        Inspect u ->
        ( forall (j :: objJ).
          (CatObj homJ j) =>
          EqMor
            homC
            (FObj @objJ @objC d j)
            (CoconeApex cTag)
            (CompMor homC (FObj @objJ @objC d j) (CoconeApex colimTag) (CoconeApex cTag) u (CoconeLeg colimTag homJ homC d j))
            (CoconeLeg cTag homJ homC d j)
        ) ->
        ( foreach (v :: homC (CoconeApex colimTag) (CoconeApex cTag)) ->
          ( forall (j :: objJ).
            (CatObj homJ j) =>
            EqMor
                homC
                (FObj @objJ @objC d j)
                (CoconeApex cTag)
                (CompMor homC (FObj @objJ @objC d j) (CoconeApex colimTag) (CoconeApex cTag) v (CoconeLeg colimTag homJ homC d j))
                (CoconeLeg cTag homJ homC d j)
          ) ->
          EqMor homC (CoconeApex colimTag) (CoconeApex cTag) v u
        ) ->
        CoconeMediator homJ homC d colimTag cTag

-- | Proof that a cocone @colimTag@ is a colimit of diagram @d : J -> C@.
data IsColimit
    (homJ :: objJ -> objJ -> Type)
    (homC :: objC -> objC -> Type)
    (d :: Type)
    (colimTag :: Type)
    where
    MkIsColimit ::
        forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type}
               {d :: Type} {colimTag :: Type}.
        (GenCat homJ, GenCat homC, GenFunctor d homJ homC, CatObj homC (CoconeApex colimTag)) =>
        Cocone homJ homC d colimTag ->
        ( forall (cTag :: Type).
          Cocone homJ homC d cTag ->
          CoconeMediator homJ homC d colimTag cTag
        ) ->
        IsColimit homJ homC d colimTag

colimitSelfUniq ::
    forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type}
           {d :: Type} {colimTag :: Type}.
    IsColimit homJ homC d colimTag ->
    foreach (h :: homC (CoconeApex colimTag) (CoconeApex colimTag)) ->
    ( forall (j :: objJ).
      (CatObj homJ j) =>
      EqMor
        homC
        (FObj @objJ @objC d j)
        (CoconeApex colimTag)
        (CompMor homC (FObj @objJ @objC d j) (CoconeApex colimTag) (CoconeApex colimTag) h (CoconeLeg colimTag homJ homC d j))
        (CoconeLeg colimTag homJ homC d j)
    ) ->
    EqMor homC (CoconeApex colimTag) (CoconeApex colimTag) h (IdMor homC (CoconeApex colimTag))
colimitSelfUniq (MkIsColimit coc@(MkCocone legC _) univ) h eqH =
    case univ @colimTag coc of
        MkCoconeMediator _ _ uniq -> case idSpec @_ @homC @(CoconeApex colimTag) of
            Reveal idA Refl ->
                uniq h (\ @j -> eqH @j)
                    ~== eqSym
                        ( uniq
                            idA
                            ( \ @j -> case fObjDict @_ @_ @d @homJ @homC @j of
                                Dict -> case legC @j of
                                    Reveal lj Refl -> idLeftE lj
                            )
                        )

-- | Any two colimits of the same diagram @d : J -> C@ have uniquely isomorphic apices.
colimitUnique ::
    forall {objJ} {objC} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type}
           {d :: Type} {t1 :: Type} {t2 :: Type}.
    IsColimit homJ homC d t1 ->
    IsColimit homJ homC d t2 ->
    GenCatIso homC (CoconeApex t1) (CoconeApex t2)
colimitUnique col1@(MkIsColimit coc1@(MkCocone l1C _) u1) col2@(MkIsColimit coc2@(MkCocone l2C _) u2) =
    case u1 @t2 coc2 of
        MkCoconeMediator (Reveal to Refl) toEq _ -> case u2 @t1 coc1 of
            MkCoconeMediator (Reveal from Refl) fromEq _ -> case compSpec @_ @homC from to of
                Reveal ft Refl -> case compSpec @_ @homC to from of
                    Reveal tf Refl ->
                        MkGenCatIso
                            ( Pair
                                to
                                ( Pair
                                    from
                                    ( MkIsGenCatIso
                                        ( colimitSelfUniq
                                            col1
                                            ft
                                            ( \ @j -> case fObjDict @_ @_ @d @homJ @homC @j of
                                                Dict -> case l1C @j of
                                                    Reveal l1j Refl -> case l2C @j of
                                                        Reveal l2j Refl -> compStepR from to l1j l2j l1j (toEq @j) (fromEq @j)
                                            )
                                        )
                                        ( colimitSelfUniq
                                            col2
                                            tf
                                            ( \ @j -> case fObjDict @_ @_ @d @homJ @homC @j of
                                                Dict -> case l1C @j of
                                                    Reveal l1j Refl -> case l2C @j of
                                                        Reveal l2j Refl -> compStepR to from l2j l1j l2j (fromEq @j) (toEq @j)
                                            )
                                        )
                                    )
                                )
                            )

-- ---------------------------------------------------------------------------
-- Right adjoints preserve limits (RAPL) and duals
-- ---------------------------------------------------------------------------

-- | Cone tag for the transposed cone @F (ConeApex cTag) -> d j@ in @D@ built
-- from a cone @cTag@ over @G . d@ in @C@ along an adjunction @F -| G@.
data RaplAdjConeTag
    (homC :: objC -> objC -> Type)
    (homD :: objD -> objD -> Type)
    (f :: Type)
    (g :: Type)
    (homTag :: Type)
    (cTag :: Type)

type instance
    forall objC objD (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) f g homTag cTag.
    ConeApex (RaplAdjConeTag homC homD f g homTag cTag) =
        FObj @objC @objD f (ConeApex cTag)

type instance
    forall objJ objC objD (homJ :: objJ -> objJ -> Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type)
           f g homTag cTag d j.
    ConeLeg (RaplAdjConeTag homC homD f g homTag cTag) homJ homD d j =
        HomAdjFrom homTag homC homD f g (ConeApex cTag) (FObj @objJ @objD d j) (ConeLeg cTag homJ homC (CompF g d homD) j)

-- | Cone tag for the image cone @G (ConeApex limTag) -> G (d j)@ in @C@.
data RaplLimLegTag (homD :: objD -> objD -> Type) (g :: Type) (limTag :: Type)

type instance
    forall objC objD (homD :: objD -> objD -> Type) g limTag.
    ConeApex (RaplLimLegTag homD g limTag) =
        FObj @objD @objC g (ConeApex limTag)

type instance
    forall objJ objC objD (homJ :: objJ -> objJ -> Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type)
           g limTag d j.
    ConeLeg (RaplLimLegTag homD g limTag) homJ homC (CompF g d homD) j =
        FMap g homD homC (ConeApex limTag) (FObj @objJ @objD d j) (ConeLeg limTag homJ homD d j)

homAdjNatRFrom ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {homTag :: Type} {a :: objC} {b :: objD} {b' :: objD}.
    (GenCat homC, GenCat homD, GenFunctor f homC homD, GenFunctor g homD homC, CatObj homC a, CatObj homD b, CatObj homD b') =>
    HomAdjunction homTag homC homD f g ->
    foreach (k :: homD b b') ->
    foreach (n :: homC a (FObj @objD @objC g b)) ->
    EqMor
        homD
        (FObj @objC @objD f a)
        b'
        (HomAdjFrom homTag homC homD f g a b' (CompMor homC a (FObj @objD @objC g b) (FObj @objD @objC g b') (FMap g homD homC b b' k) n))
        (CompMor homD (FObj @objC @objD f a) b b' k (HomAdjFrom homTag homC homD f g a b n))
homAdjNatRFrom (MkHomAdjunction toS fromS _ fromCong toFrom fromTo _ natR) k n =
    case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @g @homD @homC @b of
            Dict -> case fObjDict @_ @_ @g @homD @homC @b' of
                Dict -> case fromS @a @b n of
                    Reveal fn Refl -> case fMapSpec @_ @_ @g @homD @homC k of
                        Reveal gk Refl -> case compSpec @_ @homC gk n of
                            Reveal gkn Refl -> case compSpec @_ @homD k fn of
                                Reveal kfn Refl -> case toS @a @b fn of
                                    Reveal tfn Refl -> case toS @a @b' kfn of
                                        Reveal tkfn Refl ->
                                            fromCong @a @b' gkn tkfn (compCongR gk n tfn (eqSym (toFrom @a @b n)) ~== eqSym (natR @a @b @b' k fn))
                                                ~== fromTo @a @b' kfn

raplLimConeComm ::
    forall (g :: Type) {objJ} {objC} {objD} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {d :: Type} {limTag :: Type} {i :: objJ} {j :: objJ}.
    (GenCat homJ, GenCat homC, GenCat homD, GenFunctor g homD homC, GenFunctor d homJ homD, CatObj homD (ConeApex limTag), CatObj homJ i, CatObj homJ j) =>
    Cone homJ homD d limTag ->
    foreach (k :: homJ i j) ->
    EqMor
        homC
        (FObj @objD @objC g (ConeApex limTag))
        (FObj @objD @objC g (FObj @objJ @objD d j))
        (CompMor homC (FObj @objD @objC g (ConeApex limTag)) (FObj @objD @objC g (FObj @objJ @objD d i)) (FObj @objD @objC g (FObj @objJ @objD d j)) (FMap g homD homC (FObj @objJ @objD d i) (FObj @objJ @objD d j) (FMap d homJ homD i j k)) (FMap g homD homC (ConeApex limTag) (FObj @objJ @objD d i) (ConeLeg limTag homJ homD d i)))
        (FMap g homD homC (ConeApex limTag) (FObj @objJ @objD d j) (ConeLeg limTag homJ homD d j))
raplLimConeComm (MkCone legC legComm) k =
    case fObjDict @_ @_ @d @homJ @homD @i of
        Dict -> case fObjDict @_ @_ @d @homJ @homD @j of
            Dict -> case fObjDict @_ @_ @g @homD @homC @(ConeApex limTag) of
                Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objJ @objD d i) of
                    Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objJ @objD d j) of
                        Dict -> case legC @i of
                            Reveal li Refl -> case legC @j of
                                Reveal lj Refl -> case fMapSpec @_ @_ @d @homJ @homD k of
                                    Reveal dk Refl -> case compSpec @_ @homD dk li of
                                        Reveal dkLi Refl ->
                                            eqSym (fMapComp @_ @_ @g @homD @homC dk li)
                                                ~== fMapCong @_ @_ @g @homD @homC dkLi lj (legComm k)

raplAdjConeComm ::
    forall {objJ} {objC} {objD} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {homTag :: Type} {d :: Type} {cTag :: Type} {i :: objJ} {j :: objJ}.
    (GenCat homJ, GenCat homC, GenCat homD, GenFunctor f homC homD, GenFunctor g homD homC, GenFunctor d homJ homD, CatObj homC (ConeApex cTag), CatObj homJ i, CatObj homJ j) =>
    HomAdjunction homTag homC homD f g ->
    Cone homJ homC (CompF g d homD) cTag ->
    foreach (k :: homJ i j) ->
    EqMor
        homD
        (FObj @objC @objD f (ConeApex cTag))
        (FObj @objJ @objD d j)
        (CompMor homD (FObj @objC @objD f (ConeApex cTag)) (FObj @objJ @objD d i) (FObj @objJ @objD d j) (FMap d homJ homD i j k) (HomAdjFrom homTag homC homD f g (ConeApex cTag) (FObj @objJ @objD d i) (ConeLeg cTag homJ homC (CompF g d homD) i)))
        (HomAdjFrom homTag homC homD f g (ConeApex cTag) (FObj @objJ @objD d j) (ConeLeg cTag homJ homC (CompF g d homD) j))
raplAdjConeComm hadj@(MkHomAdjunction _ _ _ fromCong _ _ _ _) (MkCone cLeg cComm) k =
    case fObjDict @_ @_ @d @homJ @homD @i of
        Dict -> case fObjDict @_ @_ @d @homJ @homD @j of
            Dict -> case fObjDict @_ @_ @f @homC @homD @(ConeApex cTag) of
                Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objJ @objD d i) of
                    Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objJ @objD d j) of
                        Dict -> case cLeg @i of
                            Reveal ci Refl -> case cLeg @j of
                                Reveal cj Refl -> case fMapSpec @_ @_ @d @homJ @homD k of
                                    Reveal dk Refl -> case fMapSpec @_ @_ @g @homD @homC dk of
                                        Reveal gdk Refl -> case compSpec @_ @homC gdk ci of
                                            Reveal gdkCi Refl ->
                                                eqSym (homAdjNatRFrom hadj dk ci) ~== fromCong @(ConeApex cTag) @(FObj @objJ @objD d j) gdkCi cj (cComm k)

raplBuildAdjCone ::
    forall {objJ} {objC} {objD} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {homTag :: Type} {d :: Type} {cTag :: Type}.
    (GenCat homJ, GenCat homC, GenCat homD, GenFunctor f homC homD, GenFunctor g homD homC, GenFunctor d homJ homD, CatObj homC (ConeApex cTag)) =>
    HomAdjunction homTag homC homD f g ->
    Cone homJ homC (CompF g d homD) cTag ->
    Cone homJ homD d (RaplAdjConeTag homC homD f g homTag cTag)
raplBuildAdjCone hadj@(MkHomAdjunction _ fromS _ _ _ _ _ _) cone@(MkCone cLeg _) =
    case fObjDict @_ @_ @f @homC @homD @(ConeApex cTag) of
        Dict ->
            MkCone
                ( \ @j -> case fObjDict @_ @_ @d @homJ @homD @j of
                    Dict -> case cLeg @j of
                        Reveal cj Refl -> fromS @(ConeApex cTag) @(FObj @objJ @objD d j) cj
                )
                (\ @_ @_ k -> raplAdjConeComm hadj cone k)

raplMediator ::
    forall {objJ} {objC} {objD} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {homTag :: Type} {d :: Type} {limTag :: Type} {cTag :: Type}.
    (GenCat homJ, GenCat homC, GenCat homD, GenFunctor f homC homD, GenFunctor g homD homC, GenFunctor d homJ homD, CatObj homD (ConeApex limTag), CatObj homC (ConeApex cTag)) =>
    HomAdjunction homTag homC homD f g ->
    IsLimit homJ homD d limTag ->
    Cone homJ homC (CompF g d homD) cTag ->
    ConeMediator homJ homC (CompF g d homD) (RaplLimLegTag homD g limTag) cTag
raplMediator hadj@(MkHomAdjunction toS fromS toCong fromCong toFrom _ _ natR) (MkIsLimit (MkCone lC _) limU) cone@(MkCone cC _) =
    case fObjDict @_ @_ @f @homC @homD @(ConeApex cTag) of
        Dict -> case fObjDict @_ @_ @g @homD @homC @(ConeApex limTag) of
            Dict -> case limU @(RaplAdjConeTag homC homD f g homTag cTag) (raplBuildAdjCone hadj cone) of
                MkConeMediator (Reveal uD Refl) uDEq uDUniq -> case toS @(ConeApex cTag) @(ConeApex limTag) uD of
                    Reveal uC Refl ->
                        MkConeMediator
                            (Reveal uC Refl)
                            ( \ @j -> case fObjDict @_ @_ @d @homJ @homD @j of
                                Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objJ @objD d j) of
                                    Dict -> case lC @j of
                                        Reveal lj Refl -> case cC @j of
                                            Reveal cj Refl -> case compSpec @_ @homD lj uD of
                                                Reveal ljuD Refl -> case fromS @(ConeApex cTag) @(FObj @objJ @objD d j) cj of
                                                    Reveal fcj Refl ->
                                                        eqSym (natR @(ConeApex cTag) @(ConeApex limTag) @(FObj @objJ @objD d j) lj uD)
                                                            ~== toCong @(ConeApex cTag) @(FObj @objJ @objD d j) ljuD fcj (uDEq @j)
                                                            ~== toFrom @(ConeApex cTag) @(FObj @objJ @objD d j) cj
                            )
                            ( \v eqV -> case fromS @(ConeApex cTag) @(ConeApex limTag) v of
                                Reveal fv Refl ->
                                    eqSym (toFrom @(ConeApex cTag) @(ConeApex limTag) v)
                                        ~== toCong
                                            @(ConeApex cTag)
                                            @(ConeApex limTag)
                                            fv
                                            uD
                                            ( uDUniq
                                                fv
                                                ( \ @j -> case fObjDict @_ @_ @d @homJ @homD @j of
                                                    Dict -> case fObjDict @_ @_ @g @homD @homC @(FObj @objJ @objD d j) of
                                                        Dict -> case lC @j of
                                                            Reveal lj Refl -> case cC @j of
                                                                Reveal cj Refl -> case fMapSpec @_ @_ @g @homD @homC lj of
                                                                    Reveal glj Refl -> case compSpec @_ @homC glj v of
                                                                        Reveal gljV Refl ->
                                                                            eqSym (homAdjNatRFrom hadj lj v)
                                                                                ~== fromCong @(ConeApex cTag) @(FObj @objJ @objD d j) gljV cj (eqV @j)
                                                )
                                            )
                            )

-- | Right Adjoints Preserve Limits (RAPL): if @F -| G@ is an adjunction and
-- @limTag@ is a limit cone of @d : J -> D@, then @RaplLimLegTag homD g limTag@
-- is a limit cone of @G . d : J -> C@ with apex @G (ConeApex limTag)@.
rightAdjointPreservesLimit ::
    forall {objJ} {objC} {objD} {homJ :: objJ -> objJ -> Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type}
           {d :: Type} {limTag :: Type}.
    Adjunction homC homD f g etaTag epsTag ->
    IsLimit homJ homD d limTag ->
    IsLimit homJ homC (CompF g d homD) (RaplLimLegTag homD g limTag)
rightAdjointPreservesLimit adj@(MkAdjunction _ _ _ _) lim@(MkIsLimit cone@(MkCone lC _) _) =
    case fObjDict @_ @_ @g @homD @homC @(ConeApex limTag) of
        Dict ->
            MkIsLimit
                ( MkCone
                    ( \ @j -> case fObjDict @_ @_ @d @homJ @homD @j of
                        Dict -> case lC @j of
                            Reveal lj Refl -> fMapSpec @_ @_ @g @homD @homC lj
                    )
                    (\ @_ @_ k -> raplLimConeComm @g cone k)
                )
                (\ @_ c@(MkCone _ _) -> raplMediator (adjunctionToHomAdj adj) lim c)

-- | Corollary of RAPL: right adjoints preserve terminal objects.
rightAdjointPreservesTerminal ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type} {one :: objD}.
    Adjunction homC homD f g etaTag epsTag ->
    Terminal homD one ->
    Terminal homC (FObj @objD @objC g one)
rightAdjointPreservesTerminal adj (MkTerminal termU) =
    case adj of
        MkAdjunction _ _ _ _ -> case adjunctionToHomAdj adj of
            MkHomAdjunction toS fromS toCong _ toFrom _ _ _ ->
                case fObjDict @_ @_ @g @homD @homC @one of
                    Dict ->
                        MkTerminal
                            ( \ @x -> case fObjDict @_ @_ @f @homC @homD @x of
                                Dict -> case termU @(FObj @objC @objD f x) of
                                    MkTerminalMor (Reveal uD Refl) uniqD -> case toS @x @one uD of
                                        Reveal uC Refl ->
                                            MkTerminalMor
                                                (Reveal uC Refl)
                                                ( \v -> case fromS @x @one v of
                                                    Reveal fv Refl -> eqSym (toFrom @x @one v) ~== toCong @x @one fv uD (uniqD fv)
                                                )
                            )

-- | Corollary of RAPL: right adjoints preserve binary products.
rightAdjointPreservesProduct ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type}
           {a :: objD} {b :: objD} {p :: objD} {pi1 :: homD p a} {pi2 :: homD p b}.
    Adjunction homC homD f g etaTag epsTag ->
    BinProduct homD a b p pi1 pi2 ->
    BinProduct
        homC
        (FObj @objD @objC g a)
        (FObj @objD @objC g b)
        (FObj @objD @objC g p)
        (FMap g homD homC p a pi1)
        (FMap g homD homC p b pi2)
rightAdjointPreservesProduct adj (MkBinProduct (Reveal mp1 Refl) (Reveal mp2 Refl) prodU) =
    case adj of
        MkAdjunction _ _ _ _ -> case adjunctionToHomAdj adj of
            hadj@(MkHomAdjunction toS fromS toCong fromCong toFrom _ _ natR) ->
                case fObjDict @_ @_ @g @homD @homC @a of
                    Dict -> case fObjDict @_ @_ @g @homD @homC @b of
                        Dict -> case fObjDict @_ @_ @g @homD @homC @p of
                            Dict -> case fMapSpec @_ @_ @g @homD @homC mp1 of
                                Reveal gpi1 Refl -> case fMapSpec @_ @_ @g @homD @homC mp2 of
                                    Reveal gpi2 Refl ->
                                        MkBinProduct
                                            (Reveal gpi1 Refl)
                                            (Reveal gpi2 Refl)
                                            ( \ @x h1 h2 -> case fObjDict @_ @_ @f @homC @homD @x of
                                                Dict -> case fromS @x @a h1 of
                                                    Reveal fh1 Refl -> case fromS @x @b h2 of
                                                        Reveal fh2 Refl -> case prodU @(FObj @objC @objD f x) fh1 fh2 of
                                                            MkProductMediator (Reveal uD Refl) eq1D eq2D uniqD -> case toS @x @p uD of
                                                                Reveal uC Refl -> case compSpec @_ @homD mp1 uD of
                                                                    Reveal lhs1 Refl -> case compSpec @_ @homD mp2 uD of
                                                                        Reveal lhs2 Refl ->
                                                                            MkProductMediator
                                                                                (Reveal uC Refl)
                                                                                (eqSym (natR @x @p @a mp1 uD) ~== toCong @x @a lhs1 fh1 eq1D ~== toFrom @x @a h1)
                                                                                (eqSym (natR @x @p @b mp2 uD) ~== toCong @x @b lhs2 fh2 eq2D ~== toFrom @x @b h2)
                                                                                ( \v ev1 ev2 -> case fromS @x @p v of
                                                                                    Reveal fv Refl -> case compSpec @_ @homC gpi1 v of
                                                                                        Reveal gpi1v Refl -> case compSpec @_ @homC gpi2 v of
                                                                                            Reveal gpi2v Refl ->
                                                                                                eqSym (toFrom @x @p v)
                                                                                                    ~== toCong
                                                                                                        @x
                                                                                                        @p
                                                                                                        fv
                                                                                                        uD
                                                                                                        ( uniqD
                                                                                                            fv
                                                                                                            (eqSym (homAdjNatRFrom hadj mp1 v) ~== fromCong @x @a gpi1v h1 ev1)
                                                                                                            (eqSym (homAdjNatRFrom hadj mp2 v) ~== fromCong @x @b gpi2v h2 ev2)
                                                                                                        )
                                                                                )
                                            )

-- | Corollary of RAPL: right adjoints preserve pullbacks.
rightAdjointPreservesPullback ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type}
           {a :: objD} {b :: objD} {c :: objD}
           {p :: objD} {p1 :: homD p a} {p2 :: homD p b}.
    Adjunction homC homD f g etaTag epsTag ->
    foreach (f0 :: homD a c) ->
    foreach (g0 :: homD b c) ->
    Pullback homD a b c f0 g0 p p1 p2 ->
    Pullback
        homC
        (FObj @objD @objC g a)
        (FObj @objD @objC g b)
        (FObj @objD @objC g c)
        (FMap g homD homC a c f0)
        (FMap g homD homC b c g0)
        (FObj @objD @objC g p)
        (FMap g homD homC p a p1)
        (FMap g homD homC p b p2)
rightAdjointPreservesPullback adj mf0 mg0 (MkPullback (Reveal mp1 Refl) (Reveal mp2 Refl) sqD pbU) =
    case adj of
        MkAdjunction _ _ _ _ -> case adjunctionToHomAdj adj of
            hadj@(MkHomAdjunction toS fromS toCong fromCong toFrom _ _ natR) ->
                case fObjDict @_ @_ @g @homD @homC @a of
                    Dict -> case fObjDict @_ @_ @g @homD @homC @b of
                        Dict -> case fObjDict @_ @_ @g @homD @homC @c of
                            Dict -> case fObjDict @_ @_ @g @homD @homC @p of
                                Dict -> case fMapSpec @_ @_ @g @homD @homC mf0 of
                                    Reveal gf0 Refl -> case fMapSpec @_ @_ @g @homD @homC mg0 of
                                        Reveal gg0 Refl -> case fMapSpec @_ @_ @g @homD @homC mp1 of
                                            Reveal gp1 Refl -> case fMapSpec @_ @_ @g @homD @homC mp2 of
                                                Reveal gp2 Refl -> case compSpec @_ @homD mf0 mp1 of
                                                    Reveal f0p1 Refl -> case compSpec @_ @homD mg0 mp2 of
                                                        Reveal g0p2 Refl ->
                                                            MkPullback
                                                                (Reveal gp1 Refl)
                                                                (Reveal gp2 Refl)
                                                                (eqSym (fMapComp @_ @_ @g @homD @homC mf0 mp1) ~== fMapCong @_ @_ @g @homD @homC f0p1 g0p2 sqD ~== fMapComp @_ @_ @g @homD @homC mg0 mp2)
                                                                ( \ @x h1 h2 eqH -> case fObjDict @_ @_ @f @homC @homD @x of
                                                                    Dict -> case fromS @x @a h1 of
                                                                        Reveal fh1 Refl -> case fromS @x @b h2 of
                                                                            Reveal fh2 Refl -> case compSpec @_ @homC gf0 h1 of
                                                                                Reveal gf0h1 Refl -> case compSpec @_ @homC gg0 h2 of
                                                                                    Reveal gg0h2 Refl ->
                                                                                        case pbU @(FObj @objC @objD f x) fh1 fh2 (eqSym (homAdjNatRFrom hadj mf0 h1) ~== fromCong @x @c gf0h1 gg0h2 eqH ~== homAdjNatRFrom hadj mg0 h2) of
                                                                                            MkPullbackMediator (Reveal uD Refl) eq1D eq2D uniqD -> case toS @x @p uD of
                                                                                                Reveal uC Refl -> case compSpec @_ @homD mp1 uD of
                                                                                                    Reveal lhs1 Refl -> case compSpec @_ @homD mp2 uD of
                                                                                                        Reveal lhs2 Refl ->
                                                                                                            MkPullbackMediator
                                                                                                                (Reveal uC Refl)
                                                                                                                (eqSym (natR @x @p @a mp1 uD) ~== toCong @x @a lhs1 fh1 eq1D ~== toFrom @x @a h1)
                                                                                                                (eqSym (natR @x @p @b mp2 uD) ~== toCong @x @b lhs2 fh2 eq2D ~== toFrom @x @b h2)
                                                                                                                ( \v ev1 ev2 -> case fromS @x @p v of
                                                                                                                    Reveal fv Refl -> case compSpec @_ @homC gp1 v of
                                                                                                                        Reveal gp1v Refl -> case compSpec @_ @homC gp2 v of
                                                                                                                            Reveal gp2v Refl ->
                                                                                                                                eqSym (toFrom @x @p v)
                                                                                                                                    ~== toCong
                                                                                                                                        @x
                                                                                                                                        @p
                                                                                                                                        fv
                                                                                                                                        uD
                                                                                                                                        ( uniqD
                                                                                                                                            fv
                                                                                                                                            (eqSym (homAdjNatRFrom hadj mp1 v) ~== fromCong @x @a gp1v h1 ev1)
                                                                                                                                            (eqSym (homAdjNatRFrom hadj mp2 v) ~== fromCong @x @b gp2v h2 ev2)
                                                                                                                                        )
                                                                                                                )
                                                                )

-- | Dual corollary: left adjoints preserve initial objects.
leftAdjointPreservesInitial ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type} {zero :: objC}.
    Adjunction homC homD f g etaTag epsTag ->
    Initial homC zero ->
    Initial homD (FObj @objC @objD f zero)
leftAdjointPreservesInitial adj (MkInitial initU) =
    case adj of
        MkAdjunction _ _ _ _ -> case adjunctionToHomAdj adj of
            MkHomAdjunction toS fromS _ fromCong _ fromTo _ _ ->
                case fObjDict @_ @_ @f @homC @homD @zero of
                    Dict ->
                        MkInitial
                            ( \ @y -> case fObjDict @_ @_ @g @homD @homC @y of
                                Dict -> case initU @(FObj @objD @objC g y) of
                                    MkInitialMor (Reveal uC Refl) uniqC -> case fromS @zero @y uC of
                                        Reveal uD Refl ->
                                            MkInitialMor
                                                (Reveal uD Refl)
                                                ( \v -> case toS @zero @y v of
                                                    Reveal tv Refl -> eqSym (fromTo @zero @y v) ~== fromCong @zero @y tv uC (uniqC tv)
                                                )
                            )

-- | Dual corollary: left adjoints preserve binary coproducts.
leftAdjointPreservesCoproduct ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
           {f :: Type} {g :: Type} {etaTag :: Type} {epsTag :: Type}
           {a :: objC} {b :: objC} {c :: objC} {inl :: homC a c} {inr :: homC b c}.
    Adjunction homC homD f g etaTag epsTag ->
    BinCoproduct homC a b c inl inr ->
    BinCoproduct
        homD
        (FObj @objC @objD f a)
        (FObj @objC @objD f b)
        (FObj @objC @objD f c)
        (FMap f homC homD a c inl)
        (FMap f homC homD b c inr)
leftAdjointPreservesCoproduct adj (MkBinCoproduct (Reveal mi1 Refl) (Reveal mi2 Refl) copU) =
    case adj of
        MkAdjunction _ _ _ _ -> case adjunctionToHomAdj adj of
            MkHomAdjunction toS fromS toCong fromCong toFrom fromTo natL _ ->
                case fObjDict @_ @_ @f @homC @homD @a of
                    Dict -> case fObjDict @_ @_ @f @homC @homD @b of
                        Dict -> case fObjDict @_ @_ @f @homC @homD @c of
                            Dict -> case fMapSpec @_ @_ @f @homC @homD mi1 of
                                Reveal finl Refl -> case fMapSpec @_ @_ @f @homC @homD mi2 of
                                    Reveal finr Refl ->
                                        MkBinCoproduct
                                            (Reveal finl Refl)
                                            (Reveal finr Refl)
                                            ( \ @y h1 h2 -> case fObjDict @_ @_ @g @homD @homC @y of
                                                Dict -> case toS @a @y h1 of
                                                    Reveal th1 Refl -> case toS @b @y h2 of
                                                        Reveal th2 Refl -> case copU @(FObj @objD @objC g y) th1 th2 of
                                                            MkCoproductMediator (Reveal uC Refl) eq1C eq2C uniqC -> case fromS @c @y uC of
                                                                Reveal uD Refl -> case compSpec @_ @homD uD finl of
                                                                    Reveal lhs1 Refl -> case compSpec @_ @homD uD finr of
                                                                        Reveal lhs2 Refl -> case toS @a @y lhs1 of
                                                                            Reveal tlhs1 Refl -> case toS @b @y lhs2 of
                                                                                Reveal tlhs2 Refl -> case toS @c @y uD of
                                                                                    Reveal tud Refl ->
                                                                                        MkCoproductMediator
                                                                                            (Reveal uD Refl)
                                                                                            (eqSym (fromTo @a @y lhs1) ~== fromCong @a @y tlhs1 th1 (natL @a @c @y uD mi1 ~== compCongL tud uC mi1 (toFrom @c @y uC) ~== eq1C) ~== fromTo @a @y h1)
                                                                                            (eqSym (fromTo @b @y lhs2) ~== fromCong @b @y tlhs2 th2 (natL @b @c @y uD mi2 ~== compCongL tud uC mi2 (toFrom @c @y uC) ~== eq2C) ~== fromTo @b @y h2)
                                                                                            ( \v ev1 ev2 -> case toS @c @y v of
                                                                                                Reveal tv Refl -> case compSpec @_ @homD v finl of
                                                                                                    Reveal vfinl Refl -> case compSpec @_ @homD v finr of
                                                                                                        Reveal vfinr Refl ->
                                                                                                            eqSym (fromTo @c @y v)
                                                                                                                ~== fromCong
                                                                                                                    @c
                                                                                                                    @y
                                                                                                                    tv
                                                                                                                    uC
                                                                                                                    ( uniqC
                                                                                                                        tv
                                                                                                                        (eqSym (natL @a @c @y v mi1) ~== toCong @a @y vfinl h1 ev1)
                                                                                                                        (eqSym (natL @b @c @y v mi2) ~== toCong @b @y vfinr h2 ev2)
                                                                                                                    )
                                                                                            )
                                            )

-- ---------------------------------------------------------------------------
-- Concrete verified limits and colimits in HaskCat
-- ---------------------------------------------------------------------------

-- | The unit type @()@ is a terminal object in 'HaskCat'.
haskTerminal :: Terminal HaskCat ()
haskTerminal =
    MkTerminal
        ( \ @_ ->
            MkTerminalMor
                (Reveal HaskToUnit Refl)
                (\v -> MkEqMor (MkHaskCatEq (haskUnitUniq v)))
        )
  where
    haskUnitUniq ::
        forall {a}.
        foreach (v :: HaskCat a ()) ->
        foreach (x :: a) ->
        EvalHask v x :~: EvalHask HaskToUnit x
    haskUnitUniq v x = case evalHaskSpec v x of
        Reveal () Refl -> Refl

-- | The empty type 'Void' is an initial object in 'HaskCat'.
haskInitial :: Initial HaskCat Void
haskInitial =
    MkInitial
        ( \ @_ ->
            MkInitialMor
                (Reveal HaskAbsurd Refl)
                (\_ -> MkEqMor (MkHaskCatEq (\z -> absurd z)))
        )

haskProdUniq ::
    forall {a} {b} {x}.
    foreach (f :: HaskCat x a) ->
    foreach (g :: HaskCat x b) ->
    foreach (v :: HaskCat x (a, b)) ->
    HaskCatEq (HaskComp HaskFst v) f ->
    HaskCatEq (HaskComp HaskSnd v) g ->
    foreach (z :: x) ->
    EvalHask v z :~: EvalHask (HaskPairFan f g) z
haskProdUniq _ _ v (MkHaskCatEq eq1) (MkHaskCatEq eq2) z =
    case evalHaskSpec v z of
        Reveal (_, _) Refl -> cong2 (,) (eq1 z) (eq2 z)

-- | Pairs @(a, b)@ with 'HaskFst' and 'HaskSnd' form a binary product in 'HaskCat'.
haskProduct :: forall a b. BinProduct HaskCat a b (a, b) HaskFst HaskSnd
haskProduct =
    MkBinProduct
        (Reveal HaskFst Refl)
        (Reveal HaskSnd Refl)
        ( \ @_ f g ->
            MkProductMediator
                (Reveal (HaskPairFan f g) Refl)
                (MkEqMor (MkHaskCatEq (\_ -> Refl)))
                (MkEqMor (MkHaskCatEq (\_ -> Refl)))
                (\v (MkEqMor eq1) (MkEqMor eq2) -> MkEqMor (MkHaskCatEq (haskProdUniq f g v eq1 eq2)))
        )

haskCoprodUniq ::
    forall {a} {b} {x}.
    foreach (f :: HaskCat a x) ->
    foreach (g :: HaskCat b x) ->
    foreach (v :: HaskCat (Either a b) x) ->
    HaskCatEq (HaskComp v HaskLeft) f ->
    HaskCatEq (HaskComp v HaskRight) g ->
    foreach (z :: Either a b) ->
    EvalHask v z :~: EvalHask (HaskEitherFan f g) z
haskCoprodUniq _ _ _ (MkHaskCatEq eq1) _ (Left x) = eq1 x
haskCoprodUniq _ _ _ _ (MkHaskCatEq eq2) (Right y) = eq2 y

-- | Disjoint sums @Either a b@ with 'HaskLeft' and 'HaskRight' form a binary coproduct in 'HaskCat'.
haskCoproduct :: forall a b. BinCoproduct HaskCat a b (Either a b) HaskLeft HaskRight
haskCoproduct =
    MkBinCoproduct
        (Reveal HaskLeft Refl)
        (Reveal HaskRight Refl)
        ( \ @_ f g ->
            MkCoproductMediator
                (Reveal (HaskEitherFan f g) Refl)
                (MkEqMor (MkHaskCatEq (\_ -> Refl)))
                (MkEqMor (MkHaskCatEq (\_ -> Refl)))
                (\v (MkEqMor eq1) (MkEqMor eq2) -> MkEqMor (MkHaskCatEq (haskCoprodUniq f g v eq1 eq2)))
        )

-- ---------------------------------------------------------------------------
-- Concrete verified finite limits in SetoidHom
-- ---------------------------------------------------------------------------

withSetoidOp ::
    forall {tag :: Type} {s :: Type} {t :: Type} {r :: Type}.
    SetoidOp tag s t ->
    (forall (op' :: SetoidOp tag s t). foreach (m :: SetoidHom s t) -> (m :~: SetoidBase op') -> r) ->
    r
withSetoidOp op k = go op
  where
    go :: foreach (op' :: SetoidOp tag s t) -> r
    go op' = k @op' (SetoidBase op') Refl

-- | Tag for the unique setoid homomorphism into the unit discrete setoid.
data SetoidToUnitTag

type instance ApplySetoidTag SetoidToUnitTag _ (DiscreteSetoid ()) _ = '()

setoidToUnitOp :: forall (s :: Type). (IsSetoid s) => SetoidOp SetoidToUnitTag s (DiscreteSetoid ())
setoidToUnitOp = MkSetoidOp (\_ -> Reveal () Refl) (\_ _ _ -> MkEqS Refl)

unitIsUnit :: foreach (u :: ()) -> u :~: '()
unitIsUnit () = Refl

-- | The discrete unit setoid @DiscreteSetoid ()@ is terminal in 'SetoidHom'.
setoidTerminal :: Terminal SetoidHom (DiscreteSetoid ())
setoidTerminal =
    MkTerminal
        ( \ @x ->
            withSetoidOp
                (setoidToUnitOp @x)
                ( \u Refl ->
                    MkTerminalMor
                        (Reveal u Refl)
                        ( \v ->
                            MkEqMor
                                ( MkSetoidHomEq
                                    ( \z -> case applySHSpec v z of
                                        Reveal u1 Refl -> MkEqS (unitIsUnit u1)
                                    )
                                )
                        )
                )
        )

-- | Existential packaging of a binary product of @a@ and @b@ at object @p@ with its projections.
data BinProductAt (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) (p :: obj) where
    MkBinProductAt ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {p :: obj}
               {pi1 :: hom p a} {pi2 :: hom p b}.
        BinProduct hom a b p pi1 pi2 ->
        BinProductAt hom a b p

data SetoidFstTag
data SetoidSndTag
data SetoidFanTag (x :: Type) (a :: Type) (b :: Type) (h1 :: SetoidHom x a) (h2 :: SetoidHom x b)

type instance ApplySetoidTag SetoidFstTag (ProdSetoid a b) a p = FstP p
type instance ApplySetoidTag SetoidSndTag (ProdSetoid a b) b p = SndP p
type instance ApplySetoidTag (SetoidFanTag x a b h1 h2) x (ProdSetoid a b) z = '(ApplySH h1 z, ApplySH h2 z)

setoidFstEval :: forall {a :: Type} {b :: Type}. foreach (p :: (a, b)) -> Inspect (FstP p)
setoidFstEval (x, _) = Reveal x Refl

setoidSndEval :: forall {a :: Type} {b :: Type}. foreach (p :: (a, b)) -> Inspect (SndP p)
setoidSndEval (_, y) = Reveal y Refl

setoidFstOp :: forall (a :: Type) (b :: Type). (IsSetoid a, IsSetoid b) => SetoidOp SetoidFstTag (ProdSetoid a b) a
setoidFstOp =
    MkSetoidOp
        setoidFstEval
        (\_ _ (MkEqS (MkProdSetoidEq ex _)) -> ex)

setoidSndOp :: forall (a :: Type) (b :: Type). (IsSetoid a, IsSetoid b) => SetoidOp SetoidSndTag (ProdSetoid a b) b
setoidSndOp =
    MkSetoidOp
        setoidSndEval
        (\_ _ (MkEqS (MkProdSetoidEq _ ey)) -> ey)

revealSetoidPair ::
    forall {a :: Type} {b :: Type}.
    foreach (x :: a) ->
    foreach (y :: b) ->
    Inspect '(x, y)
revealSetoidPair x y = Reveal (x, y) Refl

setoidFanOp ::
    forall (x :: Type) (a :: Type) (b :: Type).
    (IsSetoid x, IsSetoid a, IsSetoid b) =>
    foreach (h1 :: SetoidHom x a) ->
    foreach (h2 :: SetoidHom x b) ->
    SetoidOp (SetoidFanTag x a b h1 h2) x (ProdSetoid a b)
setoidFanOp h1 h2 =
    MkSetoidOp
        ( \z -> case applySHSpec h1 z of
            Reveal x1 Refl -> case applySHSpec h2 z of
                Reveal x2 Refl -> revealSetoidPair x1 x2
        )
        (\z1 z2 eqZ -> MkEqS (MkProdSetoidEq (respectsSH h1 z1 z2 eqZ) (respectsSH h2 z1 z2 eqZ)))

-- | 'ProdSetoid' is a binary product in 'SetoidHom'.
setoidProduct ::
    forall (a :: Type) (b :: Type).
    (IsSetoid a, IsSetoid b) =>
    BinProductAt SetoidHom a b (ProdSetoid a b)
setoidProduct =
    withSetoidOp
        (setoidFstOp @a @b)
        ( \pi1 Refl ->
            withSetoidOp
                (setoidSndOp @a @b)
                ( \pi2 Refl ->
                    MkBinProductAt
                        ( MkBinProduct
                            (Reveal pi1 Refl)
                            (Reveal pi2 Refl)
                            ( \ @x h1 h2 ->
                                withSetoidOp
                                    (setoidFanOp @x @a @b h1 h2)
                                    ( \u Refl ->
                                        MkProductMediator
                                            (Reveal u Refl)
                                            (MkEqMor (MkSetoidHomEq (\_ -> sRefl @a)))
                                            (MkEqMor (MkSetoidHomEq (\_ -> sRefl @b)))
                                            ( \_ (MkEqMor (MkSetoidHomEq ev1)) (MkEqMor (MkSetoidHomEq ev2)) ->
                                                MkEqMor
                                                    ( MkSetoidHomEq
                                                        (\z -> MkEqS (MkProdSetoidEq (ev1 z) (ev2 z)))
                                                    )
                                            )
                                    )
                            )
                        )
                )
        )

-- | Elements of the equalizer setoid of @f, g :: SetoidHom s t@.
data EqElemS (s :: Type) (t :: Type) (f :: SetoidHom s t) (g :: SetoidHom s t) where
    -- | Direct element @x :: SCarrier s@ paired with a witness that @f x == g x@.
    MkEqElemS ::
        forall {s :: Type} {t :: Type} {f :: SetoidHom s t} {g :: SetoidHom s t} {x :: SCarrier s}.
        Inspect x ->
        EqS t (ApplySH f x) (ApplySH g x) ->
        EqElemS s t f g
    -- | Mediated element @h z@ induced by @h :: SetoidHom u s@ with @f . h == g . h@.
    MkEqMedS ::
        forall {s :: Type} {t :: Type} {u :: Type} {f :: SetoidHom s t} {g :: SetoidHom s t} {h :: SetoidHom u s}.
        Inspect h ->
        SetoidHomEq u t (SetoidComp f h) (SetoidComp g h) ->
        SCarrier u ->
        EqElemS s t f g

-- | Underlying element in @SCarrier s@ of an 'EqElemS'.
type EqElemSVal :: forall {s :: Type} {t :: Type} {f :: SetoidHom s t} {g :: SetoidHom s t}. EqElemS s t f g -> SCarrier s
type family EqElemSVal e where
    EqElemSVal (MkEqElemS (_ :: Inspect x) _) = x
    EqElemSVal (MkEqMedS (_ :: Inspect h) _ z) = ApplySH h z

eqElemSValSpec ::
    forall {s :: Type} {t :: Type} {f :: SetoidHom s t} {g :: SetoidHom s t}.
    (IsSetoid s) =>
    foreach (e :: EqElemS s t f g) ->
    Inspect (EqElemSVal e)
eqElemSValSpec (MkEqElemS ix _) = ix
eqElemSValSpec (MkEqMedS (Reveal h Refl) _ z) =
    case setoidDomObj (Dict :: Dict (IsSetoid s)) h of
        Dict -> applySHSpec h z

eqElemSProof ::
    forall {s :: Type} {t :: Type} {f :: SetoidHom s t} {g :: SetoidHom s t}.
    foreach (e :: EqElemS s t f g) ->
    EqS t (ApplySH f (EqElemSVal e)) (ApplySH g (EqElemSVal e))
eqElemSProof (MkEqElemS _ pf) = pf
eqElemSProof (MkEqMedS _ (MkSetoidHomEq eqH) z) = eqH z

-- | Equalizer setoid of @f, g :: SetoidHom s t@ equating elements by their underlying @s@ value.
data EqSetoid (s :: Type) (t :: Type) (f :: SetoidHom s t) (g :: SetoidHom s t)

type instance SCarrier (EqSetoid s t f g) = EqElemS s t f g
type instance SEq (EqSetoid s t f g) e1 e2 = EqS s (EqElemSVal e1) (EqElemSVal e2)
type instance SetoidExtra (EqSetoid s t f g) = (IsSetoid s, IsSetoid t)

instance (IsSetoid s, IsSetoid t) => IsSetoid (EqSetoid s t f g) where
    sExtraDict = Dict
    sRefl = MkEqS (sRefl @s)
    sSym (MkEqS e) = MkEqS (sSym @s e)
    sTrans (MkEqS e1) (MkEqS e2) = MkEqS (sTrans @s e1 e2)

data EqInclSTag (s :: Type) (t :: Type) (f :: SetoidHom s t) (g :: SetoidHom s t)

type instance ApplySetoidTag (EqInclSTag s t f g) (EqSetoid s t f g) s e = EqElemSVal e

eqInclSOp ::
    forall (s :: Type) (t :: Type) (f :: SetoidHom s t) (g :: SetoidHom s t).
    (IsSetoid s, IsSetoid t) =>
    SetoidOp (EqInclSTag s t f g) (EqSetoid s t f g) s
eqInclSOp = MkSetoidOp eqElemSValSpec (\_ _ (MkEqS eqE) -> eqE)

data EqMedSTag
    (s :: Type)
    (t :: Type)
    (f :: SetoidHom s t)
    (g :: SetoidHom s t)
    (u :: Type)
    (h :: SetoidHom u s)
    (ih :: Inspect h)
    (eqH :: SetoidHomEq u t (SetoidComp f h) (SetoidComp g h))

type instance
    ApplySetoidTag (EqMedSTag s t f g u h ih eqH) u (EqSetoid s t f g) z =
        MkEqMedS ih eqH z

revealEqMedS ::
    forall {s :: Type} {t :: Type} {u :: Type} {f :: SetoidHom s t} {g :: SetoidHom s t} {h :: SetoidHom u s}.
    foreach (ih :: Inspect h) ->
    foreach (eqH :: SetoidHomEq u t (SetoidComp f h) (SetoidComp g h)) ->
    foreach (z :: SCarrier u) ->
    Inspect (MkEqMedS ih eqH z)
revealEqMedS ih eqH z = Reveal (MkEqMedS ih eqH z) Refl

eqMedSOp ::
    forall (s :: Type) (t :: Type) (u :: Type) (f :: SetoidHom s t) (g :: SetoidHom s t).
    (IsSetoid s, IsSetoid t, IsSetoid u) =>
    foreach (h :: SetoidHom u s) ->
    foreach (ih :: Inspect h) ->
    foreach (eqH :: SetoidHomEq u t (SetoidComp f h) (SetoidComp g h)) ->
    SetoidOp (EqMedSTag s t f g u h ih eqH) u (EqSetoid s t f g)
eqMedSOp h ih eqH =
    MkSetoidOp
        (revealEqMedS ih eqH)
        (\z1 z2 eqZ -> MkEqS (respectsSH h z1 z2 eqZ))

setoidEqRunMed ::
    forall {s :: Type} {t :: Type} {u :: Type} {f :: SetoidHom s t} {g :: SetoidHom s t}
           {eqOp :: SetoidOp (EqInclSTag s t f g) (EqSetoid s t f g) s}.
    (IsSetoid s, IsSetoid t, IsSetoid u) =>
    foreach (h :: SetoidHom u s) ->
    foreach (ih :: Inspect h) ->
    foreach (eqH :: SetoidHomEq u t (SetoidComp f h) (SetoidComp g h)) ->
    EqualizerMediator SetoidHom s (EqSetoid s t f g) (SetoidBase eqOp) u h
setoidEqRunMed h ih eqH =
    withSetoidOp
        (eqMedSOp @s @t @u @f @g h ih eqH)
        ( \med Refl ->
            MkEqualizerMediator
                (Reveal med Refl)
                (MkEqMor (MkSetoidHomEq (\_ -> sRefl @s)))
                ( \_ (MkEqMor (MkSetoidHomEq eqV)) ->
                    MkEqMor (MkSetoidHomEq (\z -> MkEqS (eqV z)))
                )
        )

-- | Constructive equalizer of any parallel pair @f, g :: SetoidHom s t@ via 'EqSetoid'.
setoidEqualizer ::
    forall {s :: Type} {t :: Type}.
    (IsSetoid s, IsSetoid t) =>
    foreach (f :: SetoidHom s t) ->
    foreach (g :: SetoidHom s t) ->
    EqualizerAt SetoidHom s t f g (EqSetoid s t f g)
setoidEqualizer f g =
    withSetoidOp
        (eqInclSOp @s @t @f @g)
        ( \eqM Refl ->
            MkEqualizerAt
                ( MkEqualizer
                    (Reveal eqM Refl)
                    (MkEqMor (MkSetoidHomEq eqElemSProof))
                    (\ @_ h (MkEqMor eqH) -> setoidEqRunMed h (Reveal h Refl) eqH)
                )
        )

-- | Elements of the pullback setoid of a cospan @a --f--> c <--g-- b@ in 'SetoidHom'.
data PbElemS (a :: Type) (b :: Type) (c :: Type) (f :: SetoidHom a c) (g :: SetoidHom b c) where
    -- | Direct fiber-product element @(x, y)@ with @f x == g y@.
    MkPbElemS ::
        forall {a :: Type} {b :: Type} {c :: Type} {f :: SetoidHom a c} {g :: SetoidHom b c}
               {x :: SCarrier a} {y :: SCarrier b}.
        Inspect x ->
        Inspect y ->
        EqS c (ApplySH f x) (ApplySH g y) ->
        PbElemS a b c f g
    -- | Mediated element @(h1 z, h2 z)@ induced by a cone @(h1, h2)@ with @f . h1 == g . h2@.
    MkPbMedS ::
        forall {a :: Type} {b :: Type} {c :: Type} {u :: Type}
               {f :: SetoidHom a c} {g :: SetoidHom b c}
               {h1 :: SetoidHom u a} {h2 :: SetoidHom u b}.
        Inspect h1 ->
        Inspect h2 ->
        SetoidHomEq u c (SetoidComp f h1) (SetoidComp g h2) ->
        SCarrier u ->
        PbElemS a b c f g

-- | First projection of a 'PbElemS' at the type level.
type PbElemSFst :: forall {a :: Type} {b :: Type} {c :: Type} {f :: SetoidHom a c} {g :: SetoidHom b c}. PbElemS a b c f g -> SCarrier a
type family PbElemSFst e where
    PbElemSFst (MkPbElemS (_ :: Inspect x) _ _) = x
    PbElemSFst (MkPbMedS (_ :: Inspect h1) _ _ z) = ApplySH h1 z

-- | Second projection of a 'PbElemS' at the type level.
type PbElemSSnd :: forall {a :: Type} {b :: Type} {c :: Type} {f :: SetoidHom a c} {g :: SetoidHom b c}. PbElemS a b c f g -> SCarrier b
type family PbElemSSnd e where
    PbElemSSnd (MkPbElemS _ (_ :: Inspect y) _) = y
    PbElemSSnd (MkPbMedS _ (_ :: Inspect h2) _ z) = ApplySH h2 z

pbElemSFstSpec ::
    forall {a :: Type} {b :: Type} {c :: Type} {f :: SetoidHom a c} {g :: SetoidHom b c}.
    (IsSetoid a) =>
    foreach (e :: PbElemS a b c f g) ->
    Inspect (PbElemSFst e)
pbElemSFstSpec (MkPbElemS ix _ _) = ix
pbElemSFstSpec (MkPbMedS (Reveal h1 Refl) _ _ z) =
    case setoidDomObj (Dict :: Dict (IsSetoid a)) h1 of
        Dict -> applySHSpec h1 z

pbElemSSndSpec ::
    forall {a :: Type} {b :: Type} {c :: Type} {f :: SetoidHom a c} {g :: SetoidHom b c}.
    (IsSetoid b) =>
    foreach (e :: PbElemS a b c f g) ->
    Inspect (PbElemSSnd e)
pbElemSSndSpec (MkPbElemS _ iy _) = iy
pbElemSSndSpec (MkPbMedS _ (Reveal h2 Refl) _ z) =
    case setoidDomObj (Dict :: Dict (IsSetoid b)) h2 of
        Dict -> applySHSpec h2 z

pbElemSProof ::
    forall {a :: Type} {b :: Type} {c :: Type} {f :: SetoidHom a c} {g :: SetoidHom b c}.
    foreach (e :: PbElemS a b c f g) ->
    EqS c (ApplySH f (PbElemSFst e)) (ApplySH g (PbElemSSnd e))
pbElemSProof (MkPbElemS _ _ pf) = pf
pbElemSProof (MkPbMedS _ _ (MkSetoidHomEq eqH) z) = eqH z

-- | Componentwise setoid equivalence on 'PbElemS'.
type PbElemSEq ::
    forall (a :: Type) ->
    forall (b :: Type) ->
    forall (c :: Type) ->
    forall (f :: SetoidHom a c) ->
    forall (g :: SetoidHom b c) ->
    PbElemS a b c f g -> PbElemS a b c f g -> Type
data PbElemSEq a b c f g e1 e2 where
    MkPbElemSEq ::
        forall {a :: Type} {b :: Type} {c :: Type} {f :: SetoidHom a c} {g :: SetoidHom b c}
               {e1 :: PbElemS a b c f g} {e2 :: PbElemS a b c f g}.
        EqS a (PbElemSFst e1) (PbElemSFst e2) ->
        EqS b (PbElemSSnd e1) (PbElemSSnd e2) ->
        PbElemSEq a b c f g e1 e2

-- | Pullback setoid of a cospan @a --f--> c <--g-- b@ in 'SetoidHom'.
data PbSetoid (a :: Type) (b :: Type) (c :: Type) (f :: SetoidHom a c) (g :: SetoidHom b c)

type instance SCarrier (PbSetoid a b c f g) = PbElemS a b c f g
type instance SEq (PbSetoid a b c f g) e1 e2 = PbElemSEq a b c f g e1 e2
type instance SetoidExtra (PbSetoid a b c f g) = (IsSetoid a, IsSetoid b, IsSetoid c)

instance (IsSetoid a, IsSetoid b, IsSetoid c) => IsSetoid (PbSetoid a b c f g) where
    sExtraDict = Dict
    sRefl = MkEqS (MkPbElemSEq (sRefl @a) (sRefl @b))
    sSym (MkEqS (MkPbElemSEq e1 e2)) = MkEqS (MkPbElemSEq (sSym @a e1) (sSym @b e2))
    sTrans (MkEqS (MkPbElemSEq e1 e2)) (MkEqS (MkPbElemSEq e1' e2')) =
        MkEqS (MkPbElemSEq (sTrans @a e1 e1') (sTrans @b e2 e2'))

data PbP1STag (a :: Type) (b :: Type) (c :: Type) (f :: SetoidHom a c) (g :: SetoidHom b c)
data PbP2STag (a :: Type) (b :: Type) (c :: Type) (f :: SetoidHom a c) (g :: SetoidHom b c)

type instance ApplySetoidTag (PbP1STag a b c f g) (PbSetoid a b c f g) a e = PbElemSFst e
type instance ApplySetoidTag (PbP2STag a b c f g) (PbSetoid a b c f g) b e = PbElemSSnd e

pbP1SOp ::
    forall (a :: Type) (b :: Type) (c :: Type) (f :: SetoidHom a c) (g :: SetoidHom b c).
    (IsSetoid a, IsSetoid b, IsSetoid c) =>
    SetoidOp (PbP1STag a b c f g) (PbSetoid a b c f g) a
pbP1SOp = MkSetoidOp pbElemSFstSpec (\_ _ (MkEqS (MkPbElemSEq e1 _)) -> e1)

pbP2SOp ::
    forall (a :: Type) (b :: Type) (c :: Type) (f :: SetoidHom a c) (g :: SetoidHom b c).
    (IsSetoid a, IsSetoid b, IsSetoid c) =>
    SetoidOp (PbP2STag a b c f g) (PbSetoid a b c f g) b
pbP2SOp = MkSetoidOp pbElemSSndSpec (\_ _ (MkEqS (MkPbElemSEq _ e2)) -> e2)

data PbMedSTag
    (a :: Type)
    (b :: Type)
    (c :: Type)
    (f :: SetoidHom a c)
    (g :: SetoidHom b c)
    (u :: Type)
    (h1 :: SetoidHom u a)
    (h2 :: SetoidHom u b)
    (ih1 :: Inspect h1)
    (ih2 :: Inspect h2)
    (eqH :: SetoidHomEq u c (SetoidComp f h1) (SetoidComp g h2))

type instance
    ApplySetoidTag (PbMedSTag a b c f g u h1 h2 ih1 ih2 eqH) u (PbSetoid a b c f g) z =
        MkPbMedS ih1 ih2 eqH z

revealPbMedS ::
    forall {a :: Type} {b :: Type} {c :: Type} {u :: Type}
           {f :: SetoidHom a c} {g :: SetoidHom b c}
           {h1 :: SetoidHom u a} {h2 :: SetoidHom u b}.
    foreach (ih1 :: Inspect h1) ->
    foreach (ih2 :: Inspect h2) ->
    foreach (eqH :: SetoidHomEq u c (SetoidComp f h1) (SetoidComp g h2)) ->
    foreach (z :: SCarrier u) ->
    Inspect (MkPbMedS ih1 ih2 eqH z)
revealPbMedS ih1 ih2 eqH z = Reveal (MkPbMedS ih1 ih2 eqH z) Refl

pbMedSOp ::
    forall (a :: Type) (b :: Type) (c :: Type) (u :: Type)
           (f :: SetoidHom a c) (g :: SetoidHom b c).
    (IsSetoid a, IsSetoid b, IsSetoid c, IsSetoid u) =>
    foreach (h1 :: SetoidHom u a) ->
    foreach (h2 :: SetoidHom u b) ->
    foreach (ih1 :: Inspect h1) ->
    foreach (ih2 :: Inspect h2) ->
    foreach (eqH :: SetoidHomEq u c (SetoidComp f h1) (SetoidComp g h2)) ->
    SetoidOp (PbMedSTag a b c f g u h1 h2 ih1 ih2 eqH) u (PbSetoid a b c f g)
pbMedSOp h1 h2 ih1 ih2 eqH =
    MkSetoidOp
        (revealPbMedS ih1 ih2 eqH)
        (\z1 z2 eqZ -> MkEqS (MkPbElemSEq (respectsSH h1 z1 z2 eqZ) (respectsSH h2 z1 z2 eqZ)))

setoidPbRunMed ::
    forall {a :: Type} {b :: Type} {c :: Type} {u :: Type}
           {f :: SetoidHom a c} {g :: SetoidHom b c}
           {p1Op :: SetoidOp (PbP1STag a b c f g) (PbSetoid a b c f g) a}
           {p2Op :: SetoidOp (PbP2STag a b c f g) (PbSetoid a b c f g) b}.
    (IsSetoid a, IsSetoid b, IsSetoid c, IsSetoid u) =>
    foreach (h1 :: SetoidHom u a) ->
    foreach (h2 :: SetoidHom u b) ->
    foreach (ih1 :: Inspect h1) ->
    foreach (ih2 :: Inspect h2) ->
    foreach (eqH :: SetoidHomEq u c (SetoidComp f h1) (SetoidComp g h2)) ->
    PullbackMediator SetoidHom a b (PbSetoid a b c f g) (SetoidBase p1Op) (SetoidBase p2Op) u h1 h2
setoidPbRunMed h1 h2 ih1 ih2 eqH =
    withSetoidOp
        (pbMedSOp @a @b @c @u @f @g h1 h2 ih1 ih2 eqH)
        ( \med Refl ->
            MkPullbackMediator
                (Reveal med Refl)
                (MkEqMor (MkSetoidHomEq (\_ -> sRefl @a)))
                (MkEqMor (MkSetoidHomEq (\_ -> sRefl @b)))
                ( \_ (MkEqMor (MkSetoidHomEq ev1)) (MkEqMor (MkSetoidHomEq ev2)) ->
                    MkEqMor (MkSetoidHomEq (\z -> MkEqS (MkPbElemSEq (ev1 z) (ev2 z))))
                )
        )

-- | Constructive pullback of any cospan @a --f--> c <--g-- b@ in 'SetoidHom' via 'PbSetoid'.
setoidPullback ::
    forall {a :: Type} {b :: Type} {c :: Type}.
    (IsSetoid a, IsSetoid b, IsSetoid c) =>
    foreach (f :: SetoidHom a c) ->
    foreach (g :: SetoidHom b c) ->
    PullbackAt SetoidHom a b c f g (PbSetoid a b c f g)
setoidPullback f g =
    withSetoidOp
        (pbP1SOp @a @b @c @f @g)
        ( \mp1 Refl ->
            withSetoidOp
                (pbP2SOp @a @b @c @f @g)
                ( \mp2 Refl ->
                    MkPullbackAt
                        ( MkPullback
                            (Reveal mp1 Refl)
                            (Reveal mp2 Refl)
                            (MkEqMor (MkSetoidHomEq pbElemSProof))
                            (\ @_ h1 h2 (MkEqMor eqH) -> setoidPbRunMed h1 h2 (Reveal h1 Refl) (Reveal h2 Refl) eqH)
                        )
                )
        )

-- ---------------------------------------------------------------------------
-- Concrete verified limits and colimits in PreorderMor LE
-- ---------------------------------------------------------------------------

-- | @Zero@ is an initial object in the Peano preorder category @PreorderMor LE@.
natInitial :: Initial (PreorderMor LE) Zero
natInitial =
    MkInitial
        ( \ @_ ->
            MkInitialMor
                (Reveal (PreStep LEZero) Refl)
                (\_ -> MkEqMor MkThinEq)
        )

-- | Minimum (meet) of two Peano natural numbers.
minNat :: Nat -> Nat -> Nat
minNat Zero _ = Zero
minNat (Succ _) Zero = Zero
minNat (Succ m) (Succ n) = Succ (minNat m n)

-- | Type-level proof of @minNat m n <= m@.
type MinLeftLE :: forall (m :: Nat) -> forall (n :: Nat) -> LE (minNat m n) m
type family MinLeftLE m n where
    MinLeftLE Zero _ = LEZero
    MinLeftLE (Succ _) Zero = LEZero
    MinLeftLE (Succ m) (Succ n) = LESucc (MinLeftLE m n)

-- | Type-level proof of @minNat m n <= n@.
type MinRightLE :: forall (m :: Nat) -> forall (n :: Nat) -> LE (minNat m n) n
type family MinRightLE m n where
    MinRightLE Zero _ = LEZero
    MinRightLE (Succ _) Zero = LEZero
    MinRightLE (Succ m) (Succ n) = LESucc (MinRightLE m n)

revealLEZero :: forall {n :: Nat}. Inspect (LEZero :: LE Zero n)
revealLEZero = Reveal LEZero Refl

minLeftSuccSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MinLeftLE (Succ m) n)
minLeftSuccSpec _ Zero = revealLEZero
minLeftSuccSpec m (Succ n) = case minLeftSpec m n of
    Reveal r Refl -> Reveal (LESucc r) Refl

minLeftSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MinLeftLE m n)
minLeftSpec Zero _ = revealLEZero
minLeftSpec (Succ m) n = minLeftSuccSpec m n

minRightSuccSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MinRightLE (Succ m) n)
minRightSuccSpec _ Zero = revealLEZero
minRightSuccSpec m (Succ n) = case minRightSpec m n of
    Reveal r Refl -> Reveal (LESucc r) Refl

minRightSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MinRightLE m n)
minRightSpec Zero _ = revealLEZero
minRightSpec (Succ m) n = minRightSuccSpec m n

leReflSpec :: foreach (n :: Nat) -> LE n n
leReflSpec Zero = LEZero
leReflSpec (Succ n) = LESucc (leReflSpec n)

preToLE :: forall {n :: Nat}. foreach (m :: Nat) -> PreorderMor LE m n -> LE m n
preToLE mv PreId = leReflSpec mv
preToLE _ (PreStep mn) = mn

leMinGlb :: forall {x :: Nat} {m :: Nat} {n :: Nat}. LE x m -> LE x n -> LE x (minNat m n)
leMinGlb LEZero _ = LEZero
leMinGlb (LESucc xm) (LESucc xn) = LESucc (leMinGlb xm xn)

-- | Meet @minNat m n@ is the binary product of @m@ and @n@ in @PreorderMor LE@.
natMeetProduct ::
    forall (m :: Nat) (n :: Nat).
    (KnownPeano m, KnownPeano n) =>
    BinProduct (PreorderMor LE) m n (minNat m n) (PreStep (MinLeftLE m n)) (PreStep (MinRightLE m n))
natMeetProduct =
    case peanoSpec @m of
        Reveal mv Refl -> case peanoSpec @n of
            Reveal nv Refl -> case minLeftSpec mv nv of
                Reveal ml Refl -> case minRightSpec mv nv of
                    Reveal mr Refl ->
                        MkBinProduct
                            (Reveal (PreStep ml) Refl)
                            (Reveal (PreStep mr) Refl)
                            ( \ @_ f g -> case f of
                                PreId -> case g of
                                    PreId -> go (PreStep (leMinGlb (leReflSpec mv) (leReflSpec mv)))
                                    PreStep gn -> go (PreStep (leMinGlb (leReflSpec mv) gn))
                                PreStep fm -> case g of
                                    PreId -> go (PreStep (leMinGlb fm (leReflSpec nv)))
                                    PreStep gn -> go (PreStep (leMinGlb fm gn))
                            )
  where
    go ::
        forall {x :: Nat} {f :: PreorderMor LE x m} {g :: PreorderMor LE x n}.
        foreach (u :: PreorderMor LE x (minNat m n)) ->
        ProductMediator (PreorderMor LE) m n (minNat m n) (PreStep (MinLeftLE m n)) (PreStep (MinRightLE m n)) x f g
    go u = MkProductMediator (Reveal u Refl) (MkEqMor MkThinEq) (MkEqMor MkThinEq) (\_ _ _ -> MkEqMor MkThinEq)

-- | Maximum (join) of two Peano natural numbers.
maxNat :: Nat -> Nat -> Nat
maxNat Zero n = n
maxNat (Succ m) Zero = Succ m
maxNat (Succ m) (Succ n) = Succ (maxNat m n)

-- | Type-level reflexivity of 'LE'.
type LeReflTy :: forall (n :: Nat) -> LE n n
type family LeReflTy n where
    LeReflTy Zero = LEZero
    LeReflTy (Succ n) = LESucc (LeReflTy n)

leReflTySpec :: foreach (n :: Nat) -> Inspect (LeReflTy n)
leReflTySpec Zero = revealLEZero
leReflTySpec (Succ n) = case leReflTySpec n of
    Reveal r Refl -> Reveal (LESucc r) Refl

-- | Type-level proof of @m <= maxNat m n@.
type MaxLeftLE :: forall (m :: Nat) -> forall (n :: Nat) -> LE m (maxNat m n)
type family MaxLeftLE m n where
    MaxLeftLE Zero _ = LEZero
    MaxLeftLE (Succ m) Zero = LESucc (LeReflTy m)
    MaxLeftLE (Succ m) (Succ n) = LESucc (MaxLeftLE m n)

-- | Type-level proof of @n <= maxNat m n@.
type MaxRightLE :: forall (m :: Nat) -> forall (n :: Nat) -> LE n (maxNat m n)
type family MaxRightLE m n where
    MaxRightLE Zero Zero = LEZero
    MaxRightLE Zero (Succ n) = LESucc (MaxRightLE Zero n)
    MaxRightLE (Succ _) Zero = LEZero
    MaxRightLE (Succ m) (Succ n) = LESucc (MaxRightLE m n)

maxLeftSuccSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MaxLeftLE (Succ m) n)
maxLeftSuccSpec m Zero = case leReflTySpec m of
    Reveal r Refl -> Reveal (LESucc r) Refl
maxLeftSuccSpec m (Succ n) = case maxLeftSpec m n of
    Reveal r Refl -> Reveal (LESucc r) Refl

maxLeftSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MaxLeftLE m n)
maxLeftSpec Zero _ = revealLEZero
maxLeftSpec (Succ m) n = maxLeftSuccSpec m n

maxRightZeroSpec :: foreach (n :: Nat) -> Inspect (MaxRightLE Zero n)
maxRightZeroSpec Zero = revealLEZero
maxRightZeroSpec (Succ n) = case maxRightZeroSpec n of
    Reveal r Refl -> Reveal (LESucc r) Refl

maxRightSuccSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MaxRightLE (Succ m) n)
maxRightSuccSpec _ Zero = revealLEZero
maxRightSuccSpec m (Succ n) = case maxRightSpec m n of
    Reveal r Refl -> Reveal (LESucc r) Refl

maxRightSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> Inspect (MaxRightLE m n)
maxRightSpec Zero n = maxRightZeroSpec n
maxRightSpec (Succ m) n = maxRightSuccSpec m n

leMaxLub :: forall {m :: Nat} {n :: Nat} {x :: Nat}. LE m x -> LE n x -> LE (maxNat m n) x
leMaxLub LEZero nx = nx
leMaxLub (LESucc mx) LEZero = LESucc mx
leMaxLub (LESucc mx) (LESucc nx) = LESucc (leMaxLub mx nx)

-- | Join @maxNat m n@ is the binary coproduct of @m@ and @n@ in @PreorderMor LE@.
natJoinCoproduct ::
    forall (m :: Nat) (n :: Nat).
    (KnownPeano m, KnownPeano n) =>
    BinCoproduct (PreorderMor LE) m n (maxNat m n) (PreStep (MaxLeftLE m n)) (PreStep (MaxRightLE m n))
natJoinCoproduct =
    case peanoSpec @m of
        Reveal mv Refl -> case peanoSpec @n of
            Reveal nv Refl -> case maxLeftSpec mv nv of
                Reveal ml Refl -> case maxRightSpec mv nv of
                    Reveal mr Refl ->
                        MkBinCoproduct
                            (Reveal (PreStep ml) Refl)
                            (Reveal (PreStep mr) Refl)
                            ( \ @_ f g ->
                                go (PreStep (leMaxLub (preToLE mv f) (preToLE nv g)))
                            )
  where
    go ::
        forall {x :: Nat} {f :: PreorderMor LE m x} {g :: PreorderMor LE n x}.
        foreach (u :: PreorderMor LE (maxNat m n) x) ->
        CoproductMediator (PreorderMor LE) m n (maxNat m n) (PreStep (MaxLeftLE m n)) (PreStep (MaxRightLE m n)) x f g
    go u = MkCoproductMediator (Reveal u Refl) (MkEqMor MkThinEq) (MkEqMor MkThinEq) (\_ _ _ -> MkEqMor MkThinEq)

