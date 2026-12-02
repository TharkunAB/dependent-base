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

{- | Setoids ('IsSetoid', 'SetoidHom'), presheaves ('PSh'), representable
presheaves ('YonedaObj'), the Yoneda embedding ('YonedaEmb'), the Yoneda Lemma
(with round-trip and naturality proofs in both arguments), and fullness and
faithfulness of the Yoneda embedding.
-}
module Data.Category.Yoneda.Dependent (
    -- * Setoids and setoid homomorphisms
    SCarrier,
    SEq,
    EqS (..),
    SetoidExtra,
    IsSetoid (..),
    (~==~),
    DiscreteSetoid,
    HomSetoid,
    FstP,
    SndP,
    ProdSetoid,
    ProdSetoidEq (..),
    ExpSetoid,
    SetoidFun (..),
    ApplySF,
    SetoidFunEq (..),
    ApplySetoidTag,
    SetoidOp (..),
    SetoidHom (..),
    ApplySH,
    setoidCodObj,
    setoidDomObj,
    applySHSpec,
    applySFSpec,
    respectsSH,
    SetoidHomEq (..),
    SetoidProdF,
    SetoidExpF,

    -- * Presheaves and representable functors
    PSh (..),
    EvalPShAct,
    pshCodObj,
    pshDomObj,
    evalPShActSpec,
    pshRespects,
    pshNaturality,
    PShEq (..),
    YonedaObj,
    PostCompNT,
    postCompNT,
    YonedaEmb,

    -- * Yoneda Lemma
    YonedaToTy,
    yonedaToSpec,
    yonedaFrom,
    yonedaToFrom,
    yonedaFromTo,
    yonedaNatObj,
    yonedaNatPresheaf,

    -- * Fullness and faithfulness of the Yoneda embedding
    yonedaFull,
    yonedaFaithful,
    yonedaFullAndFaithful,
    yonedaReflectsIso,
) where

import Data.Category.Dependent (CompMor, IdMor, MorEq)
import Data.Category.Functor.Dependent (
    CatObj,
    Dict (..),
    EqMor (..),
    FMap,
    FObj,
    FullAndFaithful (..),
    FullPreimage (..),
    FunctorExtra,
    GenCat (..),
    GenCatIso (..),
    GenFunctor (..),
    GenNatTrans (..),
    IsFaithful (..),
    IsFull (..),
    IsGenCatIso (..),
    NtComp,
    OpCat (..),
    OpCatEq (..),
    PropagatesObj (..),
    UnOpCat,
    compCongL,
    compCongR,
    fullFaithfulReflectsIso,
    unOpCatSpec,
    (~==),
 )
import Data.Kind (Constraint, Type)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), sym, trans, (:~:) (Refl))
import Prelude ()

{- Note [FunExt-free setoids and the Yoneda Lemma]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Presheaves @C^op -> Setoid@ map each object of @C@ to a setoid (a carrier type
equipped with an equivalence relation 'SEq') and each morphism to a setoid
homomorphism ('SetoidHom') that preserves equivalence. Pointwise equivalence of
setoid homomorphisms ('SetoidHomEq') avoids any function extensionality axiom.

Every 'IsSetoid' exposes a structural constraint witness 'sExtraDict' so that
'SetoidHom' constructors stay constraint-free and promotable while runtime
evaluation ('applySHSpec') and congruence ('respectsSH') recover component
'IsSetoid' and 'GenCat' dictionaries from the source and target setoid indices.

For a category @homC@ and object @c@, the representable presheaf
@YonedaObj homC c@ sends @a@ to @HomSetoid homC a c@ and acts on morphisms by
precomposition ('SetoidPreComp'). The Yoneda embedding @YonedaEmb homC@ sends
@g :: homC c d@ to postcomposition ('PShPostComp'). The Yoneda Lemma gives a
natural bijection between presheaf morphisms @PSh homC (YonedaObj homC c) f@
and elements of @SCarrier (FObj f c)@, proving fullness and faithfulness of the
Yoneda embedding directly.
-}

-- ---------------------------------------------------------------------------
-- Setoids: carrier, equivalence relation, and standard constructions
-- ---------------------------------------------------------------------------

-- | Carrier type of a tagged setoid object @s@.
type SCarrier :: Type -> Type
type family SCarrier s

-- | Equivalence relation on the carrier of a tagged setoid object @s@.
type SEq :: forall (s :: Type) -> SCarrier s -> SCarrier s -> Type
type family SEq s x y

-- | Injective newtype wrapper around 'SEq' for clean setoid equational chains.
type EqS :: forall (s :: Type) -> SCarrier s -> SCarrier s -> Type
newtype EqS s x y = MkEqS
    { unEqS :: SEq s x y
    }

-- | Structural constraint witness attached to a setoid tag @s@.
type family SetoidExtra (s :: Type) :: Constraint

-- | Setoid structure: a carrier type with a reflexive, symmetric, transitive relation.
class IsSetoid (s :: Type) where
    -- | Structural constraint witness for inspecting compound setoids.
    sExtraDict :: Dict (SetoidExtra s)

    -- | Reflexivity of setoid equivalence.
    sRefl :: forall {x :: SCarrier s}. EqS s x x

    -- | Symmetry of setoid equivalence.
    sSym :: forall {x :: SCarrier s} {y :: SCarrier s}. EqS s x y -> EqS s y x

    -- | Transitivity of setoid equivalence.
    sTrans ::
        forall {x :: SCarrier s} {y :: SCarrier s} {z :: SCarrier s}.
        EqS s x y ->
        EqS s y z ->
        EqS s x z

infixr 2 ~==~

-- | Infix transitivity chain for setoid equivalence 'EqS'.
(~==~) ::
    forall {s :: Type} {x :: SCarrier s} {y :: SCarrier s} {z :: SCarrier s}.
    (IsSetoid s) =>
    EqS s x y ->
    EqS s y z ->
    EqS s x z
(~==~) = sTrans

-- | Discrete setoid on any Haskell type @a@ with propositional equality '(:~:)'.
data DiscreteSetoid (a :: Type)

type instance SCarrier (DiscreteSetoid a) = a
type instance SEq (DiscreteSetoid a) x y = x :~: y
type instance SetoidExtra (DiscreteSetoid a) = ()

instance IsSetoid (DiscreteSetoid a) where
    sExtraDict = Dict
    sRefl = MkEqS Refl
    sSym (MkEqS e) = MkEqS (sym e)
    sTrans (MkEqS e1) (MkEqS e2) = MkEqS (trans e1 e2)

-- | Hom-setoid of morphisms @hom a b@ equated by categorical 'EqMor'.
data HomSetoid (hom :: obj -> obj -> Type) (a :: obj) (b :: obj)

type instance SCarrier (HomSetoid hom a b) = hom a b
type instance SEq (HomSetoid hom a b) f g = EqMor hom a b f g
type instance SetoidExtra (HomSetoid hom a b) = (PropagatesObj hom, CatObj hom a, CatObj hom b)

instance (PropagatesObj hom, CatObj hom a, CatObj hom b) => IsSetoid (HomSetoid hom a b) where
    sExtraDict = Dict
    sRefl = MkEqS eqRefl
    sSym (MkEqS e) = MkEqS (eqSym e)
    sTrans (MkEqS e1) (MkEqS e2) = MkEqS (eqTrans e1 e2)

-- | First projection of a promoted pair.
type family FstP (p :: (a, b)) :: a where
    FstP '(x, _) = x

-- | Second projection of a promoted pair.
type family SndP (p :: (a, b)) :: b where
    SndP '(_, y) = y

-- | Product setoid of two setoids @s@ and @t@ with componentwise equivalence.
data ProdSetoid (s :: Type) (t :: Type)

-- | Componentwise equivalence on pairs of setoid elements using 'FstP' and 'SndP'.
type ProdSetoidEq :: forall (s :: Type) -> forall (t :: Type) -> (SCarrier s, SCarrier t) -> (SCarrier s, SCarrier t) -> Type
data ProdSetoidEq s t p1 p2 where
    MkProdSetoidEq ::
        forall {s :: Type} {t :: Type} {p1 :: (SCarrier s, SCarrier t)} {p2 :: (SCarrier s, SCarrier t)}.
        EqS s (FstP p1) (FstP p2) ->
        EqS t (SndP p1) (SndP p2) ->
        ProdSetoidEq s t p1 p2

type instance SCarrier (ProdSetoid s t) = (SCarrier s, SCarrier t)
type instance SEq (ProdSetoid s t) p1 p2 = ProdSetoidEq s t p1 p2
type instance SetoidExtra (ProdSetoid s t) = (IsSetoid s, IsSetoid t)

instance (IsSetoid s, IsSetoid t) => IsSetoid (ProdSetoid s t) where
    sExtraDict = Dict
    sRefl = MkEqS (MkProdSetoidEq (sRefl @s) (sRefl @t))
    sSym (MkEqS (MkProdSetoidEq ex ey)) = MkEqS (MkProdSetoidEq (sSym @s ex) (sSym @t ey))
    sTrans (MkEqS (MkProdSetoidEq ex1 ey1)) (MkEqS (MkProdSetoidEq ex2 ey2)) =
        MkEqS (MkProdSetoidEq (sTrans @s ex1 ex2) (sTrans @t ey1 ey2))

-- | Exponential setoid of functions from a discrete domain @d@ into any setoid @a@.
data ExpSetoid (d :: Type) (a :: Type)

-- | Open type-level application for custom tagged setoid homomorphisms.
type family ApplySetoidTag (tag :: Type) (s :: Type) (t :: Type) (x :: SCarrier s) :: SCarrier t

-- | Runtime evaluator and congruence proof for a custom tagged setoid homomorphism.
data SetoidOp (tag :: Type) (s :: Type) (t :: Type) where
    MkSetoidOp ::
        forall {tag :: Type} {s :: Type} {t :: Type}.
        (IsSetoid s, IsSetoid t) =>
        (foreach (x :: SCarrier s) -> Inspect (ApplySetoidTag tag s t x)) ->
        ( foreach (x :: SCarrier s) ->
          foreach (y :: SCarrier s) ->
          EqS s x y ->
          EqS t (ApplySetoidTag tag s t x) (ApplySetoidTag tag s t y)
        ) ->
        SetoidOp tag s t

-- | Elements of the exponential setoid @ExpSetoid d a@ (defunctionalized functions @d -> SCarrier a@).
data SetoidFun (d :: Type) (a :: Type) where
    SFHom :: forall {d :: Type} {a :: Type}. SetoidHom (DiscreteSetoid d) a -> SetoidFun d a
    SFPairWith :: forall {d :: Type} {a :: Type}. SCarrier a -> SetoidFun d (ProdSetoid (DiscreteSetoid d) a)
    SFConst :: forall {d :: Type} {a :: Type}. SCarrier a -> SetoidFun d a
    SFPost :: forall {d :: Type} {a :: Type} {b :: Type}. SetoidHom a b -> SetoidFun d a -> SetoidFun d b
    SFDiag :: forall {d :: Type} {a :: Type}. SetoidFun d (ExpSetoid d a) -> SetoidFun d a

{- | Morphisms in the category of setoids: identity, composition, extensible
tagged operations, pre/post-composition on hom-setoids, and Cartesian-closed
currying/reader combinators.
-}
data SetoidHom (s :: Type) (t :: Type) where
    SetoidId :: forall (s :: Type). SetoidHom s s
    SetoidComp :: forall {s :: Type} {t :: Type} {u :: Type}. SetoidHom t u -> SetoidHom s t -> SetoidHom s u
    SetoidBase :: forall (tag :: Type) s t. SetoidOp tag s t -> SetoidHom s t
    SetoidPreComp ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}.
        hom a b ->
        SetoidHom (HomSetoid hom b c) (HomSetoid hom a c)
    SetoidPostComp ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {c :: obj} {d :: obj}.
        hom c d ->
        SetoidHom (HomSetoid hom a c) (HomSetoid hom a d)
    SetoidPairMap ::
        forall {s1 :: Type} {t1 :: Type} {s2 :: Type} {t2 :: Type}.
        SetoidHom s1 t1 ->
        SetoidHom s2 t2 ->
        SetoidHom (ProdSetoid s1 s2) (ProdSetoid t1 t2)
    SetoidExpPost ::
        forall {d :: Type} {a :: Type} {b :: Type}.
        SetoidHom a b ->
        SetoidHom (ExpSetoid d a) (ExpSetoid d b)
    SetoidCurryUnit ::
        forall {d :: Type} {a :: Type}.
        SetoidHom a (ExpSetoid d (ProdSetoid (DiscreteSetoid d) a))
    SetoidCurryCounit ::
        forall {d :: Type} {a :: Type}.
        SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) a
    SetoidReaderUnit :: forall {d :: Type} {a :: Type}. SetoidHom a (ExpSetoid d a)
    SetoidReaderJoin :: forall {d :: Type} {a :: Type}. SetoidHom (ExpSetoid d (ExpSetoid d a)) (ExpSetoid d a)

-- | Type-level application of a 'SetoidFun' element to an input @e :: d@.
type ApplySF :: forall {d :: Type} {a :: Type}. SetoidFun d a -> d -> SCarrier a
type family ApplySF k e where
    ApplySF (SFHom h) e = ApplySH h e
    ApplySF (SFPairWith x) e = '(e, x)
    ApplySF (SFConst x) _ = x
    ApplySF (SFPost h k) e = ApplySH h (ApplySF k e)
    ApplySF (SFDiag ff) e = ApplySF (ApplySF ff e) e

-- | Type-level application of a 'SetoidHom' to an element of its source setoid.
type ApplySH :: forall {s :: Type} {t :: Type}. SetoidHom s t -> SCarrier s -> SCarrier t
type family ApplySH h x where
    ApplySH SetoidId x = x
    ApplySH (SetoidComp g f) x = ApplySH g (ApplySH f x)
    ApplySH (SetoidBase @tag @s @t _) x = ApplySetoidTag tag s t x
    ApplySH (SetoidPreComp f :: SetoidHom (HomSetoid hom b c) (HomSetoid hom a c)) g = CompMor hom a b c g f
    ApplySH (SetoidPostComp g :: SetoidHom (HomSetoid hom a c) (HomSetoid hom a d)) h = CompMor hom a c d g h
    ApplySH (SetoidPairMap h1 h2) p = '(ApplySH h1 (FstP p), ApplySH h2 (SndP p))
    ApplySH (SetoidExpPost h) k = SFPost h k
    ApplySH SetoidCurryUnit x = SFPairWith x
    ApplySH SetoidCurryCounit p = ApplySF (SndP p) (FstP p)
    ApplySH SetoidReaderUnit x = SFConst x
    ApplySH SetoidReaderJoin ff = SFDiag ff

-- | Pointwise setoid equivalence for elements of 'ExpSetoid'.
type SetoidFunEq :: forall (d :: Type) -> forall (a :: Type) -> SetoidFun d a -> SetoidFun d a -> Type
data SetoidFunEq d a k1 k2 where
    MkSetoidFunEq ::
        forall {d :: Type} {a :: Type} {k1 :: SetoidFun d a} {k2 :: SetoidFun d a}.
        (foreach (e :: d) -> EqS a (ApplySF k1 e) (ApplySF k2 e)) ->
        SetoidFunEq d a k1 k2

type instance SCarrier (ExpSetoid d a) = SetoidFun d a
type instance SEq (ExpSetoid d a) k1 k2 = SetoidFunEq d a k1 k2
type instance SetoidExtra (ExpSetoid d a) = IsSetoid a

instance (IsSetoid a) => IsSetoid (ExpSetoid d a) where
    sExtraDict = Dict
    sRefl = MkEqS (MkSetoidFunEq (\_ -> sRefl @a))
    sSym (MkEqS (MkSetoidFunEq eq)) = MkEqS (MkSetoidFunEq (\e -> sSym @a (eq e)))
    sTrans (MkEqS (MkSetoidFunEq eq1)) (MkEqS (MkSetoidFunEq eq2)) =
        MkEqS (MkSetoidFunEq (\e -> sTrans @a (eq1 e) (eq2 e)))

curryCounitCodDict ::
    forall {d :: Type} {a :: Type}.
    Dict (IsSetoid (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a))) ->
    Dict (IsSetoid a)
curryCounitCodDict Dict =
    case sExtraDict @(ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) of
        Dict -> sExtraDict @(ExpSetoid d a)

curryUnitDomDict ::
    forall {d :: Type} {a :: Type}.
    Dict (IsSetoid (ExpSetoid d (ProdSetoid (DiscreteSetoid d) a))) ->
    Dict (IsSetoid a)
curryUnitDomDict Dict =
    case sExtraDict @(ExpSetoid d (ProdSetoid (DiscreteSetoid d) a)) of
        Dict -> case sExtraDict @(ProdSetoid (DiscreteSetoid d) a) of
            Dict -> Dict

-- | Propagate 'IsSetoid' forward from source to target along any 'SetoidHom'.
setoidCodObj ::
    forall {s :: Type} {t :: Type}.
    Dict (IsSetoid s) ->
    SetoidHom s t ->
    Dict (IsSetoid t)
setoidCodObj d SetoidId = d
setoidCodObj d (SetoidComp g f) = setoidCodObj (setoidCodObj d f) g
setoidCodObj _ (SetoidBase (MkSetoidOp _ _)) = Dict
setoidCodObj d (SetoidPreComp f) =
    case d of
        Dict -> case sExtraDict @s of
            Dict -> case domObj f of
                Dict -> Dict
setoidCodObj d (SetoidPostComp g) =
    case d of
        Dict -> case sExtraDict @s of
            Dict -> case codObj g of
                Dict -> Dict
setoidCodObj d (SetoidPairMap h1 h2) =
    case d of
        Dict -> case sExtraDict @s of
            Dict -> case setoidCodObj Dict h1 of
                Dict -> case setoidCodObj Dict h2 of
                    Dict -> Dict
setoidCodObj d (SetoidExpPost h) =
    case d of
        Dict -> case sExtraDict @s of
            Dict -> case setoidCodObj Dict h of
                Dict -> Dict
setoidCodObj d SetoidCurryUnit =
    case d of
        Dict -> Dict
setoidCodObj d SetoidCurryCounit = curryCounitCodDict d
setoidCodObj d SetoidReaderUnit =
    case d of
        Dict -> Dict
setoidCodObj d SetoidReaderJoin =
    case d of
        Dict -> case sExtraDict @s of
            Dict -> Dict

-- | Propagate 'IsSetoid' backward from target to source along any 'SetoidHom'.
setoidDomObj ::
    forall {s :: Type} {t :: Type}.
    Dict (IsSetoid t) ->
    SetoidHom s t ->
    Dict (IsSetoid s)
setoidDomObj d SetoidId = d
setoidDomObj d (SetoidComp g f) = setoidDomObj (setoidDomObj d g) f
setoidDomObj _ (SetoidBase (MkSetoidOp _ _)) = Dict
setoidDomObj d (SetoidPreComp f) =
    case d of
        Dict -> case sExtraDict @t of
            Dict -> case codObj f of
                Dict -> Dict
setoidDomObj d (SetoidPostComp g) =
    case d of
        Dict -> case sExtraDict @t of
            Dict -> case domObj g of
                Dict -> Dict
setoidDomObj d (SetoidPairMap h1 h2) =
    case d of
        Dict -> case sExtraDict @t of
            Dict -> case setoidDomObj Dict h1 of
                Dict -> case setoidDomObj Dict h2 of
                    Dict -> Dict
setoidDomObj d (SetoidExpPost h) =
    case d of
        Dict -> case sExtraDict @t of
            Dict -> case setoidDomObj Dict h of
                Dict -> Dict
setoidDomObj d SetoidCurryUnit = curryUnitDomDict d
setoidDomObj d SetoidCurryCounit =
    case d of
        Dict -> Dict
setoidDomObj d SetoidReaderUnit =
    case d of
        Dict -> case sExtraDict @t of
            Dict -> Dict
setoidDomObj d SetoidReaderJoin =
    case d of
        Dict -> case sExtraDict @t of
            Dict -> Dict

revealPair :: forall {a} {b}. foreach (x :: a) -> foreach (y :: b) -> Inspect '(x, y)
revealPair x y = Reveal (x, y) Refl

revealSFPost ::
    forall {d :: Type} {a :: Type} {b :: Type}.
    foreach (h :: SetoidHom a b) ->
    foreach (k :: SetoidFun d a) ->
    Inspect (SFPost h k)
revealSFPost h k = Reveal (SFPost h k) Refl

-- | Runtime evaluation of a 'SetoidFun' element paired with its 'Inspect' witness.
applySFSpec ::
    forall {d :: Type} {a :: Type}.
    (IsSetoid a) =>
    foreach (k :: SetoidFun d a) ->
    foreach (e :: d) ->
    Inspect (ApplySF k e)
applySFSpec (SFHom h) e = applySHSpec h e
applySFSpec (SFPairWith x) e = revealPair e x
applySFSpec (SFConst x) _ = Reveal x Refl
applySFSpec (SFPost h k) e =
    case setoidDomObj (Dict :: Dict (IsSetoid a)) h of
        Dict -> case applySFSpec k e of
            Reveal ke Refl -> applySHSpec h ke
applySFSpec (SFDiag ff) e =
    case applySFSpec ff e of
        Reveal ffe Refl -> applySFSpec ffe e

applySHPairMap ::
    forall {s1 :: Type} {t1 :: Type} {s2 :: Type} {t2 :: Type}.
    (IsSetoid s1, IsSetoid t1, IsSetoid s2, IsSetoid t2) =>
    foreach (h1 :: SetoidHom s1 t1) ->
    foreach (h2 :: SetoidHom s2 t2) ->
    foreach (p :: (SCarrier s1, SCarrier s2)) ->
    Inspect (ApplySH (SetoidPairMap h1 h2) p)
applySHPairMap h1 h2 (x, y) =
    case applySHSpec h1 x of
        Reveal rx Refl -> case applySHSpec h2 y of
            Reveal ry Refl -> Reveal (rx, ry) Refl

applySHCurryCounit ::
    forall {d :: Type} {a :: Type}.
    (IsSetoid a) =>
    foreach (p :: (d, SetoidFun d a)) ->
    Inspect (ApplySH (SetoidCurryCounit :: SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) a) p)
applySHCurryCounit (e, k) = applySFSpec k e

revealSFPairWith :: forall {d :: Type} {a :: Type}. foreach (x :: SCarrier a) -> Inspect (SFPairWith x :: SetoidFun d (ProdSetoid (DiscreteSetoid d) a))
revealSFPairWith x = Reveal (SFPairWith x) Refl

revealSFConst :: forall {d :: Type} {a :: Type}. foreach (x :: SCarrier a) -> Inspect (SFConst x :: SetoidFun d a)
revealSFConst x = Reveal (SFConst x) Refl

revealSFDiag :: forall {d :: Type} {a :: Type}. foreach (ff :: SetoidFun d (ExpSetoid d a)) -> Inspect (SFDiag ff)
revealSFDiag ff = Reveal (SFDiag ff) Refl

-- | Runtime evaluation of a 'SetoidHom' paired with its 'Inspect' witness.
applySHSpec ::
    forall {s :: Type} {t :: Type}.
    (IsSetoid s, IsSetoid t) =>
    foreach (h :: SetoidHom s t) ->
    foreach (x :: SCarrier s) ->
    Inspect (ApplySH h x)
applySHSpec SetoidId x = Reveal x Refl
applySHSpec (SetoidComp g f) x =
    case setoidCodObj Dict f of
        Dict -> case applySHSpec f x of
            Reveal fx Refl -> applySHSpec g fx
applySHSpec (SetoidBase (MkSetoidOp ev _)) x = ev x
applySHSpec (SetoidPreComp f) g =
    case sExtraDict @s of
        Dict -> case sExtraDict @t of
            Dict -> compSpec g f
applySHSpec (SetoidPostComp g) h =
    case sExtraDict @s of
        Dict -> case sExtraDict @t of
            Dict -> compSpec g h
applySHSpec (SetoidPairMap h1 h2) p =
    case sExtraDict @s of
        Dict -> case sExtraDict @t of
            Dict -> applySHPairMap h1 h2 p
applySHSpec (SetoidExpPost h) k = revealSFPost h k
applySHSpec SetoidCurryUnit x = revealSFPairWith x
applySHSpec SetoidCurryCounit p = applySHCurryCounit p
applySHSpec SetoidReaderUnit x = revealSFConst x
applySHSpec SetoidReaderJoin ff = revealSFDiag ff

respectsSHCurryCounit2 ::
    forall {d :: Type} {a :: Type}.
    foreach (e1 :: d) ->
    foreach (k1 :: SetoidFun d a) ->
    foreach (p2 :: (d, SetoidFun d a)) ->
    EqS (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) '(e1, k1) p2 ->
    EqS a (ApplySF k1 e1) (ApplySF (SndP p2) (FstP p2))
respectsSHCurryCounit2 e1 _ (_, _) (MkEqS (MkProdSetoidEq (MkEqS Refl) (MkEqS (MkSetoidFunEq eqK)))) =
    eqK e1

respectsSHCurryCounit ::
    forall {d :: Type} {a :: Type}.
    foreach (p1 :: (d, SetoidFun d a)) ->
    foreach (p2 :: (d, SetoidFun d a)) ->
    EqS (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) p1 p2 ->
    EqS a (ApplySH (SetoidCurryCounit :: SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) a) p1) (ApplySH (SetoidCurryCounit :: SetoidHom (ProdSetoid (DiscreteSetoid d) (ExpSetoid d a)) a) p2)
respectsSHCurryCounit (e1, k1) p2 eq = respectsSHCurryCounit2 e1 k1 p2 eq

respectsSHPairMap2 ::
    forall {s1 :: Type} {t1 :: Type} {s2 :: Type} {t2 :: Type}.
    (IsSetoid s1, IsSetoid t1, IsSetoid s2, IsSetoid t2) =>
    foreach (h1 :: SetoidHom s1 t1) ->
    foreach (h2 :: SetoidHom s2 t2) ->
    foreach (x1 :: SCarrier s1) ->
    foreach (y1 :: SCarrier s2) ->
    foreach (p2 :: (SCarrier s1, SCarrier s2)) ->
    EqS (ProdSetoid s1 s2) '(x1, y1) p2 ->
    EqS (ProdSetoid t1 t2) '(ApplySH h1 x1, ApplySH h2 y1) '(ApplySH h1 (FstP p2), ApplySH h2 (SndP p2))
respectsSHPairMap2 h1 h2 x1 y1 (x2, y2) (MkEqS (MkProdSetoidEq ex ey)) =
    MkEqS (MkProdSetoidEq (respectsSH h1 x1 x2 ex) (respectsSH h2 y1 y2 ey))

respectsSHPairMap ::
    forall {s1 :: Type} {t1 :: Type} {s2 :: Type} {t2 :: Type}.
    (IsSetoid s1, IsSetoid t1, IsSetoid s2, IsSetoid t2) =>
    foreach (h1 :: SetoidHom s1 t1) ->
    foreach (h2 :: SetoidHom s2 t2) ->
    foreach (p1 :: (SCarrier s1, SCarrier s2)) ->
    foreach (p2 :: (SCarrier s1, SCarrier s2)) ->
    EqS (ProdSetoid s1 s2) p1 p2 ->
    EqS (ProdSetoid t1 t2) (ApplySH (SetoidPairMap h1 h2) p1) (ApplySH (SetoidPairMap h1 h2) p2)
respectsSHPairMap h1 h2 (x1, y1) p2 eq = respectsSHPairMap2 h1 h2 x1 y1 p2 eq

respectsSHExpPost ::
    forall {d :: Type} {a :: Type} {b :: Type}.
    (IsSetoid a, IsSetoid b) =>
    foreach (h :: SetoidHom a b) ->
    foreach (k1 :: SetoidFun d a) ->
    foreach (k2 :: SetoidFun d a) ->
    EqS (ExpSetoid d a) k1 k2 ->
    EqS (ExpSetoid d b) (ApplySH (SetoidExpPost h :: SetoidHom (ExpSetoid d a) (ExpSetoid d b)) k1) (ApplySH (SetoidExpPost h :: SetoidHom (ExpSetoid d a) (ExpSetoid d b)) k2)
respectsSHExpPost h k1 k2 (MkEqS (MkSetoidFunEq eqK)) =
    MkEqS
        ( MkSetoidFunEq
            ( \e -> case applySFSpec k1 e of
                Reveal r1 Refl -> case applySFSpec k2 e of
                    Reveal r2 Refl -> respectsSH h r1 r2 (eqK e)
            )
        )

respectsSHReaderJoin ::
    forall {d :: Type} {a :: Type}.
    (IsSetoid a) =>
    foreach (ff1 :: SetoidFun d (ExpSetoid d a)) ->
    foreach (ff2 :: SetoidFun d (ExpSetoid d a)) ->
    EqS (ExpSetoid d (ExpSetoid d a)) ff1 ff2 ->
    EqS (ExpSetoid d a) (ApplySH (SetoidReaderJoin :: SetoidHom (ExpSetoid d (ExpSetoid d a)) (ExpSetoid d a)) ff1) (ApplySH (SetoidReaderJoin :: SetoidHom (ExpSetoid d (ExpSetoid d a)) (ExpSetoid d a)) ff2)
respectsSHReaderJoin _ _ (MkEqS (MkSetoidFunEq eqFF)) =
    MkEqS
        ( MkSetoidFunEq
            ( \e -> case eqFF e of
                MkEqS (MkSetoidFunEq eqF) -> eqF e
            )
        )

-- | Every 'SetoidHom' respects setoid equivalence on its source and target.
respectsSH ::
    forall {s :: Type} {t :: Type}.
    (IsSetoid s, IsSetoid t) =>
    foreach (h :: SetoidHom s t) ->
    foreach (x :: SCarrier s) ->
    foreach (y :: SCarrier s) ->
    EqS s x y ->
    EqS t (ApplySH h x) (ApplySH h y)
respectsSH SetoidId _ _ eq = eq
respectsSH (SetoidComp g f) x y eq =
    case setoidCodObj (Dict :: Dict (IsSetoid s)) f of
        Dict -> case applySHSpec f x of
            Reveal fx Refl -> case applySHSpec f y of
                Reveal fy Refl -> respectsSH g fx fy (respectsSH f x y eq)
respectsSH (SetoidBase (MkSetoidOp _ resp)) x y eq = resp x y eq
respectsSH (SetoidPreComp f) g1 g2 (MkEqS eq) =
    case sExtraDict @s of
        Dict -> case sExtraDict @t of
            Dict -> MkEqS (compCongL g1 g2 f eq)
respectsSH (SetoidPostComp g) h1 h2 (MkEqS eq) =
    case sExtraDict @s of
        Dict -> case sExtraDict @t of
            Dict -> MkEqS (compCongR g h1 h2 eq)
respectsSH (SetoidPairMap h1 h2) p1 p2 eq =
    case sExtraDict @s of
        Dict -> case sExtraDict @t of
            Dict -> respectsSHPairMap h1 h2 p1 p2 eq
respectsSH (SetoidExpPost h) k1 k2 eq =
    case sExtraDict @s of
        Dict -> case sExtraDict @t of
            Dict -> respectsSHExpPost h k1 k2 eq
respectsSH SetoidCurryUnit _ _ eq =
    MkEqS (MkSetoidFunEq (\_ -> MkEqS (MkProdSetoidEq (MkEqS Refl) eq)))
respectsSH SetoidCurryCounit p1 p2 eq = respectsSHCurryCounit p1 p2 eq
respectsSH SetoidReaderUnit _ _ eq = MkEqS (MkSetoidFunEq (\_ -> eq))
respectsSH SetoidReaderJoin ff1 ff2 eq =
    case sExtraDict @t of
        Dict -> respectsSHReaderJoin ff1 ff2 eq

-- | Pointwise setoid equivalence of 'SetoidHom' morphisms.
type SetoidHomEq :: forall (s :: Type) -> forall (t :: Type) -> SetoidHom s t -> SetoidHom s t -> Type
data SetoidHomEq s t h1 h2 where
    MkSetoidHomEq ::
        forall {s :: Type} {t :: Type} {h1 :: SetoidHom s t} {h2 :: SetoidHom s t}.
        (foreach (x :: SCarrier s) -> EqS t (ApplySH h1 x) (ApplySH h2 x)) ->
        SetoidHomEq s t h1 h2

type instance CatObj SetoidHom s = IsSetoid s
type instance MorEq SetoidHom s t h1 h2 = SetoidHomEq s t h1 h2
type instance IdMor SetoidHom s = SetoidId @s
type instance CompMor SetoidHom s t u g f = SetoidComp g f

setoidCompCong ::
    forall {s :: Type} {t :: Type} {u :: Type}.
    (IsSetoid s, IsSetoid t, IsSetoid u) =>
    foreach (g1 :: SetoidHom t u) ->
    foreach (g2 :: SetoidHom t u) ->
    foreach (f1 :: SetoidHom s t) ->
    foreach (f2 :: SetoidHom s t) ->
    EqMor SetoidHom t u g1 g2 ->
    EqMor SetoidHom s t f1 f2 ->
    EqMor SetoidHom s u (SetoidComp g1 f1) (SetoidComp g2 f2)
setoidCompCong g1 _ f1 f2 (MkEqMor (MkSetoidHomEq eqG)) (MkEqMor (MkSetoidHomEq eqF)) =
    MkEqMor
        ( MkSetoidHomEq
            ( \x -> case applySHSpec f1 x of
                Reveal fx1 Refl -> case applySHSpec f2 x of
                    Reveal fx2 Refl ->
                        respectsSH g1 fx1 fx2 (eqF x) ~==~ eqG fx2
            )
        )

instance GenCat SetoidHom where
    idSpec = Reveal SetoidId Refl
    compSpec g f = Reveal (SetoidComp g f) Refl
    eqRefl = MkEqMor (MkSetoidHomEq (\_ -> sRefl))
    eqSym (MkEqMor (MkSetoidHomEq e)) = MkEqMor (MkSetoidHomEq (\x -> sSym (e x)))
    eqTrans (MkEqMor (MkSetoidHomEq e1)) (MkEqMor (MkSetoidHomEq e2)) =
        MkEqMor (MkSetoidHomEq (\x -> sTrans (e1 x) (e2 x)))
    compCong = setoidCompCong
    idLeftE _ = MkEqMor (MkSetoidHomEq (\_ -> sRefl))
    idRightE _ = MkEqMor (MkSetoidHomEq (\_ -> sRefl))
    compAssocE _ _ _ = MkEqMor (MkSetoidHomEq (\_ -> sRefl))

instance PropagatesObj SetoidHom where
    domObj = setoidDomObj Dict
    codObj = setoidCodObj Dict

-- ---------------------------------------------------------------------------
-- Product and exponential endofunctors on SetoidHom
-- ---------------------------------------------------------------------------

-- | Functor tag @(DiscreteSetoid d × -)@ on 'SetoidHom'.
data SetoidProdF (d :: Type)

type instance FObj (SetoidProdF d) a = ProdSetoid (DiscreteSetoid d) a
type instance FMap (SetoidProdF d) SetoidHom SetoidHom a b h = SetoidPairMap (SetoidId @(DiscreteSetoid d)) h
type instance FunctorExtra (SetoidProdF d) SetoidHom SetoidHom = ()

setoidProdMapSpec ::
    forall (d :: Type) {a :: Type} {b :: Type}.
    foreach (h :: SetoidHom a b) ->
    Inspect (SetoidPairMap (SetoidId @(DiscreteSetoid d)) h)
setoidProdMapSpec h = Reveal (SetoidPairMap SetoidId h) Refl

setoidProdMapCongGo ::
    forall (d :: Type) {a :: Type} {b :: Type}.
    foreach (m1 :: SetoidHom a b) ->
    foreach (m2 :: SetoidHom a b) ->
    EqMor SetoidHom a b m1 m2 ->
    foreach (p :: (d, SCarrier a)) ->
    EqS
        (ProdSetoid (DiscreteSetoid d) b)
        (ApplySH (SetoidPairMap (SetoidId @(DiscreteSetoid d)) m1) p)
        (ApplySH (SetoidPairMap (SetoidId @(DiscreteSetoid d)) m2) p)
setoidProdMapCongGo _ _ (MkEqMor (MkSetoidHomEq eq)) (_, x) =
    MkEqS (MkProdSetoidEq (MkEqS Refl) (eq x))

setoidProdMapCong ::
    forall (d :: Type) {a :: Type} {b :: Type}.
    foreach (h1 :: SetoidHom a b) ->
    foreach (h2 :: SetoidHom a b) ->
    EqMor SetoidHom a b h1 h2 ->
    EqMor SetoidHom (ProdSetoid (DiscreteSetoid d) a) (ProdSetoid (DiscreteSetoid d) b) (SetoidPairMap (SetoidId @(DiscreteSetoid d)) h1) (SetoidPairMap (SetoidId @(DiscreteSetoid d)) h2)
setoidProdMapCong h1 h2 eq = MkEqMor (MkSetoidHomEq (setoidProdMapCongGo @d h1 h2 eq))

setoidProdMapId ::
    forall (d :: Type) (a :: Type).
    (IsSetoid a) =>
    foreach (p :: (d, SCarrier a)) ->
    EqS (ProdSetoid (DiscreteSetoid d) a) (ApplySH (SetoidPairMap (SetoidId @(DiscreteSetoid d)) (SetoidId @a)) p) p
setoidProdMapId (_, _) = sRefl

setoidProdMapComp ::
    forall (d :: Type) {a :: Type} {b :: Type} {c :: Type}.
    (IsSetoid c) =>
    foreach (g :: SetoidHom b c) ->
    foreach (h :: SetoidHom a b) ->
    foreach (p :: (d, SCarrier a)) ->
    EqS
        (ProdSetoid (DiscreteSetoid d) c)
        (ApplySH (SetoidPairMap (SetoidId @(DiscreteSetoid d)) (SetoidComp g h)) p)
        (ApplySH (SetoidComp (SetoidPairMap (SetoidId @(DiscreteSetoid d)) g) (SetoidPairMap (SetoidId @(DiscreteSetoid d)) h)) p)
setoidProdMapComp _ _ (_, _) = sRefl

instance GenFunctor (SetoidProdF d) SetoidHom SetoidHom where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec = setoidProdMapSpec @d
    fMapCong = setoidProdMapCong @d
    fMapId @a = MkEqMor (MkSetoidHomEq (setoidProdMapId @d @a))
    fMapComp g h = MkEqMor (MkSetoidHomEq (setoidProdMapComp @d g h))

-- | Functor tag @ExpSetoid d@ (discrete-domain exponential) on 'SetoidHom'.
data SetoidExpF (d :: Type)

type instance FObj (SetoidExpF d) a = ExpSetoid d a
type instance FMap (SetoidExpF d) SetoidHom SetoidHom a b h = SetoidExpPost h :: SetoidHom (ExpSetoid d a) (ExpSetoid d b)
type instance FunctorExtra (SetoidExpF d) SetoidHom SetoidHom = ()

setoidExpMapSpec ::
    forall (d :: Type) {a :: Type} {b :: Type}.
    foreach (h :: SetoidHom a b) ->
    Inspect (SetoidExpPost h :: SetoidHom (ExpSetoid d a) (ExpSetoid d b))
setoidExpMapSpec h = Reveal (SetoidExpPost h) Refl

setoidExpMapCong ::
    forall (d :: Type) {a :: Type} {b :: Type}.
    (IsSetoid a, IsSetoid b) =>
    foreach (h1 :: SetoidHom a b) ->
    foreach (h2 :: SetoidHom a b) ->
    EqMor SetoidHom a b h1 h2 ->
    EqMor SetoidHom (ExpSetoid d a) (ExpSetoid d b) (SetoidExpPost h1) (SetoidExpPost h2)
setoidExpMapCong _ _ (MkEqMor (MkSetoidHomEq eq)) =
    MkEqMor
        ( MkSetoidHomEq
            ( \k ->
                MkEqS
                    ( MkSetoidFunEq
                        ( \e -> case applySFSpec k e of
                            Reveal ke Refl -> eq ke
                        )
                    )
            )
        )

instance GenFunctor (SetoidExpF d) SetoidHom SetoidHom where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec = setoidExpMapSpec @d
    fMapCong = setoidExpMapCong @d
    fMapId = MkEqMor (MkSetoidHomEq (\_ -> MkEqS (MkSetoidFunEq (\_ -> sRefl))))
    fMapComp _ _ = MkEqMor (MkSetoidHomEq (\_ -> MkEqS (MkSetoidFunEq (\_ -> sRefl))))

-- ---------------------------------------------------------------------------
-- Presheaf category PSh homC = [C^op, Setoid], YonedaObj, and YonedaEmb
-- ---------------------------------------------------------------------------

-- | Representable presheaf tag @Hom(-, c) : C^op -> Setoid@.
data YonedaObj (homC :: objC -> objC -> Type) (c :: objC)

type instance FObj (YonedaObj homC c) a = HomSetoid homC a c
type instance FMap (YonedaObj homC c) (OpCat homC) SetoidHom a b m = SetoidPreComp (UnOpCat m)
type instance FunctorExtra (YonedaObj homC c) (OpCat homC) SetoidHom = (PropagatesObj homC, CatObj homC c)

yonedaObjMapSpec ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) {a :: objC} {b :: objC}.
    foreach (m :: OpCat homC a b) ->
    Inspect (SetoidPreComp (UnOpCat m) :: SetoidHom (HomSetoid homC a c) (HomSetoid homC b c))
yonedaObjMapSpec (MkOpCat f) = Reveal (SetoidPreComp f) Refl

yonedaObjMapCong ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) {a :: objC} {b :: objC}.
    (PropagatesObj homC, CatObj homC a, CatObj homC b, CatObj homC c) =>
    foreach (m1 :: OpCat homC a b) ->
    foreach (m2 :: OpCat homC a b) ->
    EqMor (OpCat homC) a b m1 m2 ->
    EqMor SetoidHom (HomSetoid homC a c) (HomSetoid homC b c) (SetoidPreComp (UnOpCat m1)) (SetoidPreComp (UnOpCat m2))
yonedaObjMapCong m1 m2 (MkEqMor (MkOpCatEq eqM)) =
    case unOpCatSpec m1 of
        Pair f1 Refl -> case unOpCatSpec m2 of
            Pair f2 Refl ->
                MkEqMor (MkSetoidHomEq (\h -> MkEqS (compCongR h f1 f2 eqM)))

yonedaObjMapId ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (a :: objC).
    (PropagatesObj homC, CatObj homC a, CatObj homC c) =>
    EqMor SetoidHom (HomSetoid homC a c) (HomSetoid homC a c) (SetoidPreComp (IdMor homC a)) (SetoidId @(HomSetoid homC a c))
yonedaObjMapId = MkEqMor (MkSetoidHomEq (\h -> MkEqS (idRightE h)))

yonedaObjMapComp ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (a :: objC) (b :: objC) (d :: objC).
    (PropagatesObj homC, CatObj homC a, CatObj homC b, CatObj homC d, CatObj homC c) =>
    foreach (m2 :: OpCat homC b d) ->
    foreach (m1 :: OpCat homC a b) ->
    EqMor
        SetoidHom
        (HomSetoid homC a c)
        (HomSetoid homC d c)
        (SetoidPreComp (UnOpCat (CompMor (OpCat homC) a b d m2 m1)))
        (SetoidComp (SetoidPreComp (UnOpCat m2)) (SetoidPreComp (UnOpCat m1)))
yonedaObjMapComp (MkOpCat f2) (MkOpCat f1) =
    MkEqMor (MkSetoidHomEq (\h -> MkEqS (eqSym (compAssocE h f1 f2))))

instance (PropagatesObj homC, CatObj homC c) => GenFunctor (YonedaObj homC c) (OpCat homC) SetoidHom where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec = yonedaObjMapSpec @homC @c
    fMapCong = yonedaObjMapCong @homC @c
    fMapId @a = yonedaObjMapId @homC @c @a
    fMapComp = yonedaObjMapComp @homC @c

-- | Tag for the postcomposition natural transformation @Hom(-, g) : Hom(-, c) => Hom(-, d)@.
data PostCompNT (homC :: objC -> objC -> Type) (c :: objC) (d :: objC) (g :: homC c d)

type instance
    NtComp (PostCompNT homC c d g) (OpCat homC) SetoidHom (YonedaObj homC c) (YonedaObj homC d) a =
        SetoidPostComp g

postCompNat ::
    forall {objC} (homC :: objC -> objC -> Type) {c :: objC} {d :: objC} (a :: objC) (b :: objC).
    (PropagatesObj homC, CatObj homC a, CatObj homC b, CatObj homC c, CatObj homC d) =>
    foreach (g :: homC c d) ->
    foreach (m :: OpCat homC a b) ->
    EqMor
        SetoidHom
        (HomSetoid homC a c)
        (HomSetoid homC b d)
        (SetoidComp (SetoidPostComp g) (SetoidPreComp (UnOpCat m)))
        (SetoidComp (SetoidPreComp (UnOpCat m)) (SetoidPostComp g))
postCompNat g (MkOpCat f) =
    MkEqMor (MkSetoidHomEq (\h -> MkEqS (eqSym (compAssocE g h f))))

-- | Natural transformation induced by postcomposition with @g :: homC c d@.
postCompNT ::
    forall {objC} (homC :: objC -> objC -> Type) {c :: objC} {d :: objC}.
    (PropagatesObj homC, CatObj homC c, CatObj homC d) =>
    foreach (g :: homC c d) ->
    GenNatTrans (PostCompNT homC c d g) (OpCat homC) SetoidHom (YonedaObj homC c) (YonedaObj homC d)
postCompNT g =
    MkGenNatTrans
        (\ @_ -> Reveal (SetoidPostComp g) Refl)
        (\ @a @b m -> postCompNat @homC @a @b g m)

-- | Morphisms in the presheaf category @PSh homC = [C^op, Setoid]@.
data PSh (homC :: objC -> objC -> Type) (f :: Type) (g :: Type) where
    PShId :: forall {objC} {homC :: objC -> objC -> Type} (f :: Type). PSh homC f f
    PShComp ::
        forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} {h :: Type}.
        PSh homC g h ->
        PSh homC f g ->
        PSh homC f h
    PShBase ::
        forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} (tag :: Type).
        GenNatTrans tag (OpCat homC) SetoidHom f g ->
        PSh homC f g
    PShPostComp ::
        forall {objC} {homC :: objC -> objC -> Type} {c :: objC} {d :: objC}.
        homC c d ->
        PSh homC (YonedaObj homC c) (YonedaObj homC d)
    PShYonedaFrom ::
        forall {objC} {homC :: objC -> objC -> Type} (c :: objC) (f :: Type).
        Dict (GenFunctor f (OpCat homC) SetoidHom) ->
        Dict (CatObj homC c) ->
        SCarrier (FObj f c) ->
        PSh homC (YonedaObj homC c) f

-- | Type-level action of a presheaf morphism @m@ at object @a :: objC@ on an element @x@.
type EvalPShAct ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type}.
    PSh homC f g -> forall (a :: objC) -> SCarrier (FObj f a) -> SCarrier (FObj g a)
type family EvalPShAct m a x where
    EvalPShAct PShId _ x = x
    EvalPShAct (PShComp beta alpha) a x = EvalPShAct beta a (EvalPShAct alpha a x)
    EvalPShAct (PShBase @tag _ :: PSh homC f g) a x =
        ApplySH (NtComp tag (OpCat homC) SetoidHom f g a) x
    EvalPShAct (PShPostComp g :: PSh homC (YonedaObj homC c) (YonedaObj homC d)) a h = CompMor homC a c d g h
    EvalPShAct (PShYonedaFrom @c @f _ _ x :: PSh homC (YonedaObj homC c) f) a h =
        ApplySH (FMap f (OpCat homC) SetoidHom c a (MkOpCat h)) x

-- | Propagate presheaf well-formedness forward along any 'PSh' morphism.
pshCodObj ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type}.
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    PSh homC f g ->
    Dict (GenFunctor g (OpCat homC) SetoidHom)
pshCodObj d PShId = d
pshCodObj d (PShComp beta alpha) = pshCodObj (pshCodObj d alpha) beta
pshCodObj _ (PShBase (MkGenNatTrans _ _)) = Dict
pshCodObj d (PShPostComp m) =
    case d of
        Dict -> case fExtraDict @_ @_ @f @(OpCat homC) @SetoidHom of
            Dict -> case codObj m of
                Dict -> Dict
pshCodObj _ (PShYonedaFrom Dict _ _) = Dict

-- | Propagate presheaf well-formedness backward along any 'PSh' morphism.
pshDomObj ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type}.
    (PropagatesObj homC) =>
    Dict (GenFunctor g (OpCat homC) SetoidHom) ->
    PSh homC f g ->
    Dict (GenFunctor f (OpCat homC) SetoidHom)
pshDomObj d PShId = d
pshDomObj d (PShComp beta alpha) = pshDomObj (pshDomObj d beta) alpha
pshDomObj _ (PShBase (MkGenNatTrans _ _)) = Dict
pshDomObj d (PShPostComp m) =
    case d of
        Dict -> case fExtraDict @_ @_ @g @(OpCat homC) @SetoidHom of
            Dict -> case domObj m of
                Dict -> Dict
pshDomObj _ (PShYonedaFrom Dict Dict _) = Dict

evalPShActComp ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {mid :: Type} {g :: Type} (a :: objC).
    (GenCat homC, CatObj homC a) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    foreach (beta :: PSh homC mid g) ->
    foreach (alpha :: PSh homC f mid) ->
    foreach (x :: SCarrier (FObj f a)) ->
    Inspect (EvalPShAct beta a (EvalPShAct alpha a x))
evalPShActComp dF beta alpha x =
    case pshCodObj dF alpha of
        dMid -> case evalPShActSpecWith @a dF alpha x of
            Reveal rx Refl -> evalPShActSpecWith @a dMid beta rx

evalPShActYonedaFrom ::
    forall {objC} {homC :: objC -> objC -> Type} {c :: objC} {f :: Type} (a :: objC).
    (GenCat homC, CatObj homC a) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    Dict (CatObj homC c) ->
    foreach (x :: SCarrier (FObj f c)) ->
    foreach (h :: homC a c) ->
    Inspect (ApplySH (FMap f (OpCat homC) SetoidHom c a (MkOpCat h)) x)
evalPShActYonedaFrom Dict Dict x h =
    case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @c of
        Dict -> case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @a of
            Dict -> case fMapSpec @_ @_ @f @(OpCat homC) @SetoidHom (MkOpCat h) of
                Reveal fh Refl -> applySHSpec fh x

evalPShActSpecWith ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} (a :: objC).
    (GenCat homC, CatObj homC a) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    foreach (m :: PSh homC f g) ->
    foreach (x :: SCarrier (FObj f a)) ->
    Inspect (EvalPShAct m a x)
evalPShActSpecWith _ PShId x = Reveal x Refl
evalPShActSpecWith dF (PShComp beta alpha) x = evalPShActComp @a dF beta alpha x
evalPShActSpecWith _ (PShBase (MkGenNatTrans c _)) x =
    case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @a of
        Dict -> case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @a of
            Dict -> case c @a of
                Reveal ca Refl -> applySHSpec ca x
evalPShActSpecWith dF (PShPostComp g) h =
    case dF of
        Dict -> case fExtraDict @_ @_ @f @(OpCat homC) @SetoidHom of
            Dict -> case codObj g of
                Dict -> compSpec g h
evalPShActSpecWith _ (PShYonedaFrom dF dC x) h = evalPShActYonedaFrom @a dF dC x h

-- | Runtime evaluation of a 'PSh' morphism at object @a@ and element @x@, paired with 'Inspect'.
evalPShActSpec ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} (a :: objC).
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom, CatObj homC a) =>
    foreach (m :: PSh homC f g) ->
    foreach (x :: SCarrier (FObj f a)) ->
    Inspect (EvalPShAct m a x)
evalPShActSpec m x = evalPShActSpecWith @a Dict m x

pshRespectsComp ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {mid :: Type} {g :: Type} (a :: objC).
    (GenCat homC, CatObj homC a) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    Dict (GenFunctor g (OpCat homC) SetoidHom) ->
    foreach (beta :: PSh homC mid g) ->
    foreach (alpha :: PSh homC f mid) ->
    foreach (x :: SCarrier (FObj f a)) ->
    foreach (y :: SCarrier (FObj f a)) ->
    EqS (FObj f a) x y ->
    EqS (FObj g a) (EvalPShAct beta a (EvalPShAct alpha a x)) (EvalPShAct beta a (EvalPShAct alpha a y))
pshRespectsComp dF dG beta alpha x y eqXY =
    case pshCodObj dF alpha of
        dMid -> case evalPShActSpecWith @a dF alpha x of
            Reveal rx Refl -> case evalPShActSpecWith @a dF alpha y of
                Reveal ry Refl -> pshRespectsWith @a dMid dG beta rx ry (pshRespectsWith @a dF dMid alpha x y eqXY)

pshRespectsYonedaFrom ::
    forall {objC} {homC :: objC -> objC -> Type} {c :: objC} {f :: Type} (a :: objC).
    (GenCat homC, CatObj homC a) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    Dict (CatObj homC c) ->
    foreach (x :: SCarrier (FObj f c)) ->
    foreach (h1 :: homC a c) ->
    foreach (h2 :: homC a c) ->
    EqS (HomSetoid homC a c) h1 h2 ->
    EqS (FObj f a) (ApplySH (FMap f (OpCat homC) SetoidHom c a (MkOpCat h1)) x) (ApplySH (FMap f (OpCat homC) SetoidHom c a (MkOpCat h2)) x)
pshRespectsYonedaFrom Dict Dict x h1 h2 (MkEqS eqH) =
    case fMapCong @_ @_ @f @(OpCat homC) @SetoidHom (MkOpCat h1) (MkOpCat h2) (MkEqMor (MkOpCatEq eqH)) of
        MkEqMor (MkSetoidHomEq eqSH) -> eqSH x

pshRespectsWith ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} (a :: objC).
    (GenCat homC, CatObj homC a) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    Dict (GenFunctor g (OpCat homC) SetoidHom) ->
    foreach (m :: PSh homC f g) ->
    foreach (x :: SCarrier (FObj f a)) ->
    foreach (y :: SCarrier (FObj f a)) ->
    EqS (FObj f a) x y ->
    EqS (FObj g a) (EvalPShAct m a x) (EvalPShAct m a y)
pshRespectsWith _ _ PShId _ _ eqXY = eqXY
pshRespectsWith dF dG (PShComp beta alpha) x y eqXY = pshRespectsComp @a dF dG beta alpha x y eqXY
pshRespectsWith _ _ (PShBase (MkGenNatTrans c _)) x y eqXY =
    case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @a of
        Dict -> case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @a of
            Dict -> case c @a of
                Reveal ca Refl -> respectsSH ca x y eqXY
pshRespectsWith dF dG (PShPostComp g) h1 h2 (MkEqS eqH) =
    case dF of
        Dict -> case dG of
            Dict -> case fExtraDict @_ @_ @f @(OpCat homC) @SetoidHom of
                Dict -> case fExtraDict @_ @_ @g @(OpCat homC) @SetoidHom of
                    Dict -> MkEqS (compCongR g h1 h2 eqH)
pshRespectsWith _ _ (PShYonedaFrom dF dC x) h1 h2 eqH = pshRespectsYonedaFrom @a dF dC x h1 h2 eqH

-- | Every presheaf morphism respects setoid equivalence at every object @a@.
pshRespects ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} (a :: objC).
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom, CatObj homC a) =>
    foreach (m :: PSh homC f g) ->
    foreach (x :: SCarrier (FObj f a)) ->
    foreach (y :: SCarrier (FObj f a)) ->
    EqS (FObj f a) x y ->
    EqS (FObj g a) (EvalPShAct m a x) (EvalPShAct m a y)
pshRespects = pshRespectsWith @a Dict Dict

pshNatComp ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {mid :: Type} {g :: Type} (a :: objC) (b :: objC).
    (GenCat homC, CatObj homC a, CatObj homC b) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    Dict (GenFunctor g (OpCat homC) SetoidHom) ->
    foreach (beta :: PSh homC mid g) ->
    foreach (alpha :: PSh homC f mid) ->
    foreach (k :: OpCat homC a b) ->
    foreach (x :: SCarrier (FObj f a)) ->
    EqS
        (FObj g b)
        (EvalPShAct beta b (EvalPShAct alpha b (ApplySH (FMap f (OpCat homC) SetoidHom a b k) x)))
        (ApplySH (FMap g (OpCat homC) SetoidHom a b k) (EvalPShAct beta a (EvalPShAct alpha a x)))
pshNatComp dF@Dict dG@Dict beta alpha k x =
    case pshCodObj dF alpha of
        dMid@Dict -> case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @a of
            Dict -> case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @b of
                Dict -> case fObjDict @_ @_ @mid @(OpCat homC) @SetoidHom @a of
                    Dict -> case fObjDict @_ @_ @mid @(OpCat homC) @SetoidHom @b of
                        Dict -> case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @b of
                            Dict -> case fMapSpec @_ @_ @f @(OpCat homC) @SetoidHom k of
                                Reveal fk Refl -> case applySHSpec fk x of
                                    Reveal fkx Refl -> case evalPShActSpecWith @b dF alpha fkx of
                                        Reveal aFkx Refl -> case evalPShActSpecWith @a dF alpha x of
                                            Reveal ax Refl -> case fMapSpec @_ @_ @mid @(OpCat homC) @SetoidHom k of
                                                Reveal mk Refl -> case applySHSpec mk ax of
                                                    Reveal mkAx Refl ->
                                                        pshRespectsWith @b dMid dG beta aFkx mkAx (pshNaturalityWith @a @b dF dMid alpha k x)
                                                            ~==~ pshNaturalityWith @a @b dMid dG beta k ax

pshNatYonedaFrom ::
    forall {objC} {homC :: objC -> objC -> Type} {c :: objC} {f :: Type} (a :: objC) (b :: objC).
    (GenCat homC, CatObj homC a, CatObj homC b) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    Dict (CatObj homC c) ->
    foreach (x :: SCarrier (FObj f c)) ->
    foreach (k :: OpCat homC a b) ->
    foreach (h :: homC a c) ->
    EqS
        (FObj f b)
        (ApplySH (FMap f (OpCat homC) SetoidHom c b (MkOpCat (CompMor homC b a c h (UnOpCat k)))) x)
        (ApplySH (FMap f (OpCat homC) SetoidHom a b k) (ApplySH (FMap f (OpCat homC) SetoidHom c a (MkOpCat h)) x))
pshNatYonedaFrom Dict Dict x (MkOpCat u) h =
    case fMapComp @_ @_ @f @(OpCat homC) @SetoidHom (MkOpCat u) (MkOpCat h) of
        MkEqMor (MkSetoidHomEq eqComp) -> eqComp x

pshNaturalityWith ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} (a :: objC) (b :: objC).
    (GenCat homC, CatObj homC a, CatObj homC b) =>
    Dict (GenFunctor f (OpCat homC) SetoidHom) ->
    Dict (GenFunctor g (OpCat homC) SetoidHom) ->
    foreach (m :: PSh homC f g) ->
    foreach (k :: OpCat homC a b) ->
    foreach (x :: SCarrier (FObj f a)) ->
    EqS
        (FObj g b)
        (EvalPShAct m b (ApplySH (FMap f (OpCat homC) SetoidHom a b k) x))
        (ApplySH (FMap g (OpCat homC) SetoidHom a b k) (EvalPShAct m a x))
pshNaturalityWith Dict _ PShId _ _ =
    case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @b of
        Dict -> sRefl
pshNaturalityWith dF dG (PShComp beta alpha) k x = pshNatComp @a @b dF dG beta alpha k x
pshNaturalityWith _ _ (PShBase (MkGenNatTrans _ nat)) k x =
    case nat k of
        MkEqMor (MkSetoidHomEq eqNat) -> eqNat x
pshNaturalityWith Dict Dict (PShPostComp g) (MkOpCat u) h =
    case fExtraDict @_ @_ @f @(OpCat homC) @SetoidHom of
        Dict -> case fExtraDict @_ @_ @g @(OpCat homC) @SetoidHom of
            Dict -> MkEqS (eqSym (compAssocE g h u))
pshNaturalityWith _ _ (PShYonedaFrom dF dC x) k h = pshNatYonedaFrom @a @b dF dC x k h

-- | Naturality square satisfied by every morphism in the presheaf category 'PSh'.
pshNaturality ::
    forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} (a :: objC) (b :: objC).
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom, CatObj homC a, CatObj homC b) =>
    foreach (m :: PSh homC f g) ->
    foreach (k :: OpCat homC a b) ->
    foreach (x :: SCarrier (FObj f a)) ->
    EqS
        (FObj g b)
        (EvalPShAct m b (ApplySH (FMap f (OpCat homC) SetoidHom a b k) x))
        (ApplySH (FMap g (OpCat homC) SetoidHom a b k) (EvalPShAct m a x))
pshNaturality = pshNaturalityWith @a @b Dict Dict

-- | Pointwise morphism equivalence in the presheaf category 'PSh'.
type PShEq ::
    forall {objC}.
    forall (homC :: objC -> objC -> Type) ->
    forall (f :: Type) ->
    forall (g :: Type) ->
    PSh homC f g ->
    PSh homC f g ->
    Type
data PShEq homC f g m1 m2 where
    MkPShEq ::
        forall {objC} {homC :: objC -> objC -> Type} {f :: Type} {g :: Type} {m1 :: PSh homC f g} {m2 :: PSh homC f g}.
        ( forall (a :: objC).
          (CatObj homC a) =>
          foreach (x :: SCarrier (FObj f a)) ->
          EqS (FObj g a) (EvalPShAct m1 a x) (EvalPShAct m2 a x)
        ) ->
        PShEq homC f g m1 m2

type instance CatObj (PSh homC) f = GenFunctor f (OpCat homC) SetoidHom
type instance MorEq (PSh homC) f g m1 m2 = PShEq homC f g m1 m2
type instance IdMor (PSh homC) f = PShId @f
type instance CompMor (PSh homC) f g h beta alpha = PShComp beta alpha

pshEqRefl ::
    forall {objC} (homC :: objC -> objC -> Type) {f :: Type} {g :: Type} {m :: PSh homC f g}.
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom) =>
    EqMor (PSh homC) f g m m
pshEqRefl =
    MkEqMor
        ( MkPShEq
            ( \ @a _ -> case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @a of
                Dict -> sRefl
            )
        )

pshEqSym ::
    forall {objC} (homC :: objC -> objC -> Type) {f :: Type} {g :: Type} {m1 :: PSh homC f g} {m2 :: PSh homC f g}.
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom) =>
    EqMor (PSh homC) f g m1 m2 ->
    EqMor (PSh homC) f g m2 m1
pshEqSym (MkEqMor (MkPShEq e)) =
    MkEqMor
        ( MkPShEq
            ( \ @a x -> case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @a of
                Dict -> sSym (e @a x)
            )
        )

pshEqTrans ::
    forall {objC} (homC :: objC -> objC -> Type) {f :: Type} {g :: Type}
           {m1 :: PSh homC f g} {m2 :: PSh homC f g} {m3 :: PSh homC f g}.
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom) =>
    EqMor (PSh homC) f g m1 m2 ->
    EqMor (PSh homC) f g m2 m3 ->
    EqMor (PSh homC) f g m1 m3
pshEqTrans (MkEqMor (MkPShEq e1)) (MkEqMor (MkPShEq e2)) =
    MkEqMor
        ( MkPShEq
            ( \ @a x -> case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @a of
                Dict -> sTrans (e1 @a x) (e2 @a x)
            )
        )

pshIdLeft ::
    forall {objC} (homC :: objC -> objC -> Type) {f :: Type} {g :: Type}.
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom) =>
    foreach (m :: PSh homC f g) ->
    EqMor (PSh homC) f g (PShComp (PShId @g) m) m
pshIdLeft _ =
    MkEqMor
        ( MkPShEq
            ( \ @a _ -> case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @a of
                Dict -> sRefl
            )
        )

pshIdRight ::
    forall {objC} (homC :: objC -> objC -> Type) {f :: Type} {g :: Type}.
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom) =>
    foreach (m :: PSh homC f g) ->
    EqMor (PSh homC) f g (PShComp m (PShId @f)) m
pshIdRight _ =
    MkEqMor
        ( MkPShEq
            ( \ @a _ -> case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @a of
                Dict -> sRefl
            )
        )

pshCompAssoc ::
    forall {objC} (homC :: objC -> objC -> Type) {f :: Type} {g :: Type} {h :: Type} {k :: Type}.
    ( GenCat homC
    , GenFunctor f (OpCat homC) SetoidHom
    , GenFunctor g (OpCat homC) SetoidHom
    , GenFunctor h (OpCat homC) SetoidHom
    , GenFunctor k (OpCat homC) SetoidHom
    ) =>
    foreach (m3 :: PSh homC h k) ->
    foreach (m2 :: PSh homC g h) ->
    foreach (m1 :: PSh homC f g) ->
    EqMor (PSh homC) f k (PShComp (PShComp m3 m2) m1) (PShComp m3 (PShComp m2 m1))
pshCompAssoc _ _ _ =
    MkEqMor
        ( MkPShEq
            ( \ @a _ -> case fObjDict @_ @_ @k @(OpCat homC) @SetoidHom @a of
                Dict -> sRefl
            )
        )

pshCompCong ::
    forall {objC} (homC :: objC -> objC -> Type) {f :: Type} {g :: Type} {h :: Type}.
    (GenCat homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom, GenFunctor h (OpCat homC) SetoidHom) =>
    foreach (b1 :: PSh homC g h) ->
    foreach (b2 :: PSh homC g h) ->
    foreach (a1 :: PSh homC f g) ->
    foreach (a2 :: PSh homC f g) ->
    EqMor (PSh homC) g h b1 b2 ->
    EqMor (PSh homC) f g a1 a2 ->
    EqMor (PSh homC) f h (PShComp b1 a1) (PShComp b2 a2)
pshCompCong b1 _ a1 a2 (MkEqMor (MkPShEq eqB)) (MkEqMor (MkPShEq eqA)) =
    MkEqMor
        ( MkPShEq
            ( \ @a x -> case fObjDict @_ @_ @h @(OpCat homC) @SetoidHom @a of
                Dict -> case evalPShActSpec @a a1 x of
                    Reveal ra1 Refl -> case evalPShActSpec @a a2 x of
                        Reveal ra2 Refl ->
                            pshRespects @a b1 ra1 ra2 (eqA @a x) ~==~ eqB @a ra2
            )
        )

instance (PropagatesObj homC) => GenCat (PSh homC) where
    idSpec = Reveal PShId Refl
    compSpec beta alpha = Reveal (PShComp beta alpha) Refl
    eqRefl = pshEqRefl @homC
    eqSym = pshEqSym @homC
    eqTrans = pshEqTrans @homC
    compCong = pshCompCong @homC
    idLeftE = pshIdLeft @homC
    idRightE = pshIdRight @homC
    compAssocE = pshCompAssoc @homC

instance (PropagatesObj homC) => PropagatesObj (PSh homC) where
    domObj = pshDomObj Dict
    codObj = pshCodObj Dict

-- | Yoneda embedding functor tag @y : C -> PSh C@.
data YonedaEmb (homC :: objC -> objC -> Type)

type instance FObj (YonedaEmb homC) c = YonedaObj homC c
type instance FMap (YonedaEmb homC) homC (PSh homC) c d g = PShPostComp g
type instance FunctorExtra (YonedaEmb homC) homC (PSh homC) = PropagatesObj homC

yonedaEmbCong ::
    forall {objC} (homC :: objC -> objC -> Type) {c :: objC} {d :: objC}.
    (PropagatesObj homC, CatObj homC c, CatObj homC d) =>
    foreach (g1 :: homC c d) ->
    foreach (g2 :: homC c d) ->
    EqMor homC c d g1 g2 ->
    EqMor (PSh homC) (YonedaObj homC c) (YonedaObj homC d) (PShPostComp g1) (PShPostComp g2)
yonedaEmbCong g1 g2 eqG =
    MkEqMor (MkPShEq (\ @_ h -> MkEqS (compCongL g1 g2 h eqG)))

yonedaEmbId ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC).
    (PropagatesObj homC, CatObj homC c) =>
    EqMor (PSh homC) (YonedaObj homC c) (YonedaObj homC c) (PShPostComp (IdMor homC c)) (PShId @(YonedaObj homC c))
yonedaEmbId = MkEqMor (MkPShEq (\ @_ h -> MkEqS (idLeftE h)))

yonedaEmbComp ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (d :: objC) (e :: objC).
    (PropagatesObj homC, CatObj homC c, CatObj homC d, CatObj homC e) =>
    foreach (g :: homC d e) ->
    foreach (f :: homC c d) ->
    EqMor
        (PSh homC)
        (YonedaObj homC c)
        (YonedaObj homC e)
        (PShPostComp (CompMor homC c d e g f))
        (PShComp (PShPostComp g) (PShPostComp f))
yonedaEmbComp g f =
    MkEqMor (MkPShEq (\ @_ h -> MkEqS (compAssocE g f h)))

instance (PropagatesObj homC) => GenFunctor (YonedaEmb homC) homC (PSh homC) where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec g = Reveal (PShPostComp g) Refl
    fMapCong = yonedaEmbCong @homC
    fMapId @c = yonedaEmbId @homC @c
    fMapComp = yonedaEmbComp @homC

-- ---------------------------------------------------------------------------
-- The Yoneda Lemma: PSh homC (YonedaObj homC c) F  <->  SCarrier (FObj F c)
-- ---------------------------------------------------------------------------

-- | Type-level Yoneda map sending @alpha : Hom(-, c) => F@ to @alpha_c (id_c) :: SCarrier (FObj F c)@.
type YonedaToTy ::
    forall {objC} {homC :: objC -> objC -> Type} {c :: objC} {f :: Type}.
    PSh homC (YonedaObj homC c) f -> SCarrier (FObj f c)
type family YonedaToTy alpha where
    YonedaToTy (alpha :: PSh homC (YonedaObj homC c) f) = EvalPShAct alpha c (IdMor homC c)

-- | Forward direction of the Yoneda Lemma: evaluate @alpha : Hom(-, c) => F@ at @id_c@.
yonedaToSpec ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (f :: Type).
    (PropagatesObj homC, GenFunctor f (OpCat homC) SetoidHom, CatObj homC c) =>
    foreach (alpha :: PSh homC (YonedaObj homC c) f) ->
    Inspect (YonedaToTy alpha)
yonedaToSpec alpha =
    case idSpec @_ @homC @c of
        Reveal idC Refl -> evalPShActSpec @c alpha idC

-- | Backward direction of the Yoneda Lemma: lift @x :: SCarrier (FObj F c)@ to @Hom(-, c) => F@.
yonedaFrom ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (f :: Type).
    (PropagatesObj homC, GenFunctor f (OpCat homC) SetoidHom, CatObj homC c) =>
    SCarrier (FObj f c) ->
    PSh homC (YonedaObj homC c) f
yonedaFrom = PShYonedaFrom Dict Dict

-- | Yoneda Lemma round-trip 1: @yonedaTo (yonedaFrom x) == x@ in @F c@.
yonedaToFrom ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (f :: Type)
           (dF :: Dict (GenFunctor f (OpCat homC) SetoidHom))
           (dC :: Dict (CatObj homC c)).
    (PropagatesObj homC, GenFunctor f (OpCat homC) SetoidHom, CatObj homC c) =>
    foreach (x :: SCarrier (FObj f c)) ->
    EqS (FObj f c) (YonedaToTy (PShYonedaFrom @c @f dF dC x :: PSh homC (YonedaObj homC c) f)) x
yonedaToFrom x =
    case fMapId @_ @_ @f @(OpCat homC) @SetoidHom @c of
        MkEqMor (MkSetoidHomEq eqId) -> eqId x

-- | Yoneda Lemma round-trip 2: @yonedaFrom (yonedaTo alpha) == alpha@ in @PSh homC@.
yonedaFromTo ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (f :: Type)
           (dF :: Dict (GenFunctor f (OpCat homC) SetoidHom))
           (dC :: Dict (CatObj homC c)).
    (PropagatesObj homC, GenFunctor f (OpCat homC) SetoidHom, CatObj homC c) =>
    foreach (alpha :: PSh homC (YonedaObj homC c) f) ->
    EqMor (PSh homC) (YonedaObj homC c) f (PShYonedaFrom @c @f dF dC (YonedaToTy alpha)) alpha
yonedaFromTo alpha =
    MkEqMor
        ( MkPShEq
            ( \ @a h -> case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @a of
                Dict -> case idSpec @_ @homC @c of
                    Reveal idC Refl -> case compSpec @_ @homC idC h of
                        Reveal idCh Refl ->
                            sSym (pshNaturality @c @a alpha (MkOpCat h) idC)
                                ~==~ pshRespects @a alpha idCh h (MkEqS (idLeftE h))
            )
        )

-- | Naturality of the Yoneda isomorphism in the object @c@ along @g :: homC c d@.
yonedaNatObj ::
    forall {objC} (homC :: objC -> objC -> Type) {c :: objC} {d :: objC} (f :: Type).
    (PropagatesObj homC, GenFunctor f (OpCat homC) SetoidHom, CatObj homC c, CatObj homC d) =>
    foreach (g :: homC c d) ->
    foreach (alpha :: PSh homC (YonedaObj homC d) f) ->
    EqS
        (FObj f c)
        (YonedaToTy (PShComp alpha (PShPostComp g)))
        (ApplySH (FMap f (OpCat homC) SetoidHom d c (MkOpCat g)) (YonedaToTy alpha))
yonedaNatObj g alpha =
    case fObjDict @_ @_ @f @(OpCat homC) @SetoidHom @c of
        Dict -> case idSpec @_ @homC @c of
            Reveal idC Refl -> case idSpec @_ @homC @d of
                Reveal idD Refl -> case compSpec @_ @homC g idC of
                    Reveal gIdC Refl -> case compSpec @_ @homC idD g of
                        Reveal idDG Refl ->
                            pshRespects @c alpha gIdC idDG (MkEqS (idRightE g ~== eqSym (idLeftE g)))
                                ~==~ pshNaturality @d @c alpha (MkOpCat g) idD

-- | Naturality of the Yoneda isomorphism in the presheaf @f@ along @beta :: PSh homC f g@.
yonedaNatPresheaf ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (f :: Type) (g :: Type).
    (PropagatesObj homC, GenFunctor f (OpCat homC) SetoidHom, GenFunctor g (OpCat homC) SetoidHom, CatObj homC c) =>
    foreach (beta :: PSh homC f g) ->
    foreach (alpha :: PSh homC (YonedaObj homC c) f) ->
    EqS
        (FObj g c)
        (YonedaToTy (PShComp beta alpha))
        (EvalPShAct beta c (YonedaToTy alpha))
yonedaNatPresheaf _ _ =
    case fObjDict @_ @_ @g @(OpCat homC) @SetoidHom @c of
        Dict -> sRefl

-- ---------------------------------------------------------------------------
-- Fullness and faithfulness of the Yoneda embedding
-- ---------------------------------------------------------------------------

yonedaFullEq ::
    forall {objC} (homC :: objC -> objC -> Type) {c :: objC} {d :: objC}.
    (PropagatesObj homC, CatObj homC c, CatObj homC d) =>
    foreach (alpha :: PSh homC (YonedaObj homC c) (YonedaObj homC d)) ->
    foreach (h :: homC c d) ->
    YonedaToTy alpha :~: h ->
    EqMor (PSh homC) (YonedaObj homC c) (YonedaObj homC d) (PShPostComp h) alpha
yonedaFullEq alpha _ Refl =
    MkEqMor
        ( MkPShEq
            ( \ @a m -> case idSpec @_ @homC @c of
                Reveal idC Refl -> case compSpec @_ @homC idC m of
                    Reveal idCm Refl ->
                        MkEqS
                            ( unEqS (sSym (pshNaturality @c @a alpha (MkOpCat m) idC))
                                ~== unEqS (pshRespects @a alpha idCm m (MkEqS (idLeftE m)))
                            )
            )
        )

yonedaFullAt ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (d :: objC).
    (PropagatesObj homC, CatObj homC c, CatObj homC d) =>
    foreach (alpha :: PSh homC (YonedaObj homC c) (YonedaObj homC d)) ->
    FullPreimage (YonedaEmb homC) homC (PSh homC) c d alpha
yonedaFullAt alpha =
    MkFullPreimage
        ( \k -> case yonedaToSpec @homC @c @(YonedaObj homC d) alpha of
            Reveal h eqH -> k h (yonedaFullEq @homC alpha h eqH)
        )

-- | The Yoneda embedding @YonedaEmb homC@ is full.
yonedaFull ::
    forall {objC} (homC :: objC -> objC -> Type).
    (PropagatesObj homC) =>
    IsFull (YonedaEmb homC) homC (PSh homC)
yonedaFull = MkIsFull (yonedaFullAt @homC)

yonedaFaithfulProof ::
    forall {objC} (homC :: objC -> objC -> Type) {c :: objC} {d :: objC}.
    (PropagatesObj homC, CatObj homC c, CatObj homC d) =>
    foreach (g1 :: homC c d) ->
    foreach (g2 :: homC c d) ->
    EqMor (PSh homC) (YonedaObj homC c) (YonedaObj homC d) (PShPostComp g1) (PShPostComp g2) ->
    EqMor homC c d g1 g2
yonedaFaithfulProof g1 g2 (MkEqMor (MkPShEq eqPSh)) =
    case idSpec @_ @homC @c of
        Reveal idC Refl ->
            eqSym (idRightE g1)
                ~== unEqS (eqPSh @c idC)
                ~== idRightE g2

-- | The Yoneda embedding @YonedaEmb homC@ is faithful.
yonedaFaithful ::
    forall {objC} (homC :: objC -> objC -> Type).
    (PropagatesObj homC) =>
    IsFaithful (YonedaEmb homC) homC (PSh homC)
yonedaFaithful = MkIsFaithful (yonedaFaithfulProof @homC)

-- | The Yoneda embedding @YonedaEmb homC@ is both full and faithful.
yonedaFullAndFaithful ::
    forall {objC} (homC :: objC -> objC -> Type).
    (PropagatesObj homC) =>
    FullAndFaithful (YonedaEmb homC) homC (PSh homC)
yonedaFullAndFaithful = MkFullAndFaithful (yonedaFull @homC) (yonedaFaithful @homC)

-- | Corollary: two objects with isomorphic representable presheaves are isomorphic in @C@.
yonedaReflectsIso ::
    forall {objC} (homC :: objC -> objC -> Type) {c :: objC} {d :: objC}.
    (PropagatesObj homC, CatObj homC c, CatObj homC d) =>
    GenCatIso (PSh homC) (YonedaObj homC c) (YonedaObj homC d) ->
    GenCatIso homC c d
yonedaReflectsIso (MkGenCatIso (Pair to (Pair from (MkIsGenCatIso lP rP)))) =
    case yonedaFull @homC of
        MkIsFull full -> case full @c @d to of
            MkFullPreimage withPre ->
                withPre
                    ( \m eqM ->
                        let l' = compCongR from (PShPostComp m) to eqM ~== lP
                            r' = compCongL (PShPostComp m) to from eqM ~== rP
                         in fullFaithfulReflectsIso @(YonedaEmb homC) @homC @(PSh homC) (yonedaFullAndFaithful @homC) m from (MkIsGenCatIso l' r')
                    )

