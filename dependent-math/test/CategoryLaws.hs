{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

module CategoryLaws (
    checkCategoryTheory,
) where

import Data.Category.Adjunction.Dependent qualified as Adj
import Data.Category.Dependent (CompMor, IdMor, MorEq, PreorderMor (..), ThinEq (..))
import Data.Category.Functor.Dependent qualified as Fun
import Data.Category.Limits.Dependent qualified as Lim
import Data.Category.Monad.Dependent qualified as Mon
import Data.Category.Yoneda.Dependent qualified as Yon
import Data.Decision (Void)
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..), plus (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Prelude

checkFunctors :: Bool
checkFunctors =
    let two = Succ (Succ Zero)
        three = Succ two
        mSucc :: Fun.HaskCat Nat Nat
        mSucc = Fun.HaskFn Succ
        mAdd2 :: Fun.HaskCat Nat Nat
        mAdd2 = Fun.HaskFn (plus two)
        maybeOk =
            ( case Fun.fMapId @_ @_ @Fun.HaskMaybeF @Fun.HaskCat @Fun.HaskCat @Nat of
                Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq (Just two) of Refl -> True
            )
                && ( case Fun.fMapComp @_ @_ @Fun.HaskMaybeF @Fun.HaskCat @Fun.HaskCat mSucc mAdd2 of
                        Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq (Just Zero) of Refl -> True
                   )
        listOk =
            ( case Fun.fMapId @_ @_ @Fun.HaskListF @Fun.HaskCat @Fun.HaskCat @Nat of
                Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq [Zero, two] of Refl -> True
            )
                && ( case Fun.fMapComp @_ @_ @Fun.HaskListF @Fun.HaskCat @Fun.HaskCat mSucc mAdd2 of
                        Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq [Zero, three] of Refl -> True
                   )
        pairOk =
            case Fun.fMapComp @_ @_ @(Fun.HaskPairF Bool) @Fun.HaskCat @Fun.HaskCat mSucc mAdd2 of
                Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq (True, Zero) of Refl -> True
        eitherOk =
            case Fun.fMapComp @_ @_ @(Fun.HaskEitherF Bool) @Fun.HaskCat @Fun.HaskCat mSucc mAdd2 of
                Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case (eq (Left False), eq (Right Zero)) of
                    (Refl, Refl) -> True
        natOk =
            let p1 :: PreorderMor LE Zero (Succ Zero)
                p1 = PreStep LEZero
                p2 :: PreorderMor LE (Succ Zero) (Succ (Succ Zero))
                p2 = PreStep (LESucc LEZero)
             in ( case Fun.fMapComp @_ @_ @Fun.NatSuccF @(PreorderMor LE) @(PreorderMor LE) p2 p1 of
                    Fun.MkEqMor MkThinEq -> True
                )
                    && ( case Fun.fMapComp @_ @_ @(Fun.NatPlusF (Succ Zero)) @(PreorderMor LE) @(PreorderMor LE) p2 p1 of
                            Fun.MkEqMor MkThinEq -> True
                       )
        idIso = Fun.genCatIsoRefl @Fun.HaskCat @Nat
        isoOk =
            case Fun.functorPreservesIso @Fun.HaskMaybeF @Fun.HaskCat @Fun.HaskCat idIso of
                Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso (Fun.MkEqMor (Fun.MkHaskCatEq l)) (Fun.MkEqMor (Fun.MkHaskCatEq r))))) ->
                    case (l (Just two), r (Just two)) of (Refl, Refl) -> True
        interchangeOk =
            let ntId :: Fun.GenNatTrans Fun.IdGenNT Fun.HaskCat Fun.HaskCat Fun.IdF Fun.IdF
                ntId = Fun.idGenNT
             in case Fun.interchangeLaw ntId ntId ntId ntId of
                    Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq two of Refl -> True
     in maybeOk && listOk && pairOk && eitherOk && natOk && isoOk && interchangeOk

withYonedaToFrom ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (f :: Type).
    (Fun.PropagatesObj homC, Fun.GenFunctor f (Fun.OpCat homC) Yon.SetoidHom, Fun.CatObj homC c) =>
    foreach (dF :: Fun.Dict (Fun.GenFunctor f (Fun.OpCat homC) Yon.SetoidHom)) ->
    foreach (dC :: Fun.Dict (Fun.CatObj homC c)) ->
    foreach (x :: Yon.SCarrier (Fun.FObj f c)) ->
    Yon.EqS (Fun.FObj f c) (Yon.YonedaToTy (Yon.PShYonedaFrom @c @f dF dC x :: Yon.PSh homC (Yon.YonedaObj homC c) f)) x
withYonedaToFrom dF dC = Yon.yonedaToFrom @homC @c @f @dF @dC

withYonedaFromTo ::
    forall {objC} (homC :: objC -> objC -> Type) (c :: objC) (f :: Type).
    (Fun.PropagatesObj homC, Fun.GenFunctor f (Fun.OpCat homC) Yon.SetoidHom, Fun.CatObj homC c) =>
    foreach (dF :: Fun.Dict (Fun.GenFunctor f (Fun.OpCat homC) Yon.SetoidHom)) ->
    foreach (dC :: Fun.Dict (Fun.CatObj homC c)) ->
    foreach (alpha :: Yon.PSh homC (Yon.YonedaObj homC c) f) ->
    Fun.EqMor (Yon.PSh homC) (Yon.YonedaObj homC c) f (Yon.PShYonedaFrom @c @f dF dC (Yon.YonedaToTy alpha)) alpha
withYonedaFromTo dF dC = Yon.yonedaFromTo @homC @c @f @dF @dC

checkYoneda :: Bool
checkYoneda =
    let two = Succ (Succ Zero)
        mId :: Fun.HaskCat Nat Nat
        mId = Fun.HaskId
        yRep :: Yon.PSh Fun.HaskCat (Yon.YonedaObj Fun.HaskCat Nat) (Yon.YonedaObj Fun.HaskCat Nat)
        yRep = Yon.PShId
        dF1 :: Fun.Dict (Fun.GenFunctor (Yon.YonedaObj Fun.HaskCat Nat) (Fun.OpCat Fun.HaskCat) Yon.SetoidHom)
        dF1 = Fun.Dict
        dC1 :: Fun.Dict (Fun.CatObj Fun.HaskCat Nat)
        dC1 = Fun.Dict
        yToFromOk =
            case withYonedaToFrom @Fun.HaskCat @Nat @(Yon.YonedaObj Fun.HaskCat Nat) dF1 dC1 mId of
                Yon.MkEqS (Fun.MkEqMor (Fun.MkHaskCatEq eq)) -> case eq two of Refl -> True
        yFromToOk =
            case withYonedaFromTo @Fun.HaskCat @Nat @(Yon.YonedaObj Fun.HaskCat Nat) dF1 dC1 yRep of
                Fun.MkEqMor (Yon.MkPShEq eq) ->
                    case eq @Nat mId of
                        Yon.MkEqS (Fun.MkEqMor (Fun.MkHaskCatEq hEq)) -> case hEq two of Refl -> True
        yNatObjOk =
            let mSucc :: Fun.HaskCat Nat Nat
                mSucc = Fun.HaskFn Succ
             in case Yon.yonedaNatObj @Fun.HaskCat @(Yon.YonedaObj Fun.HaskCat Nat) mSucc yRep of
                    Yon.MkEqS (Fun.MkEqMor (Fun.MkHaskCatEq eq)) -> case eq two of Refl -> True
        yNatPshOk =
            case Yon.yonedaNatPresheaf @Fun.HaskCat @Nat @(Yon.YonedaObj Fun.HaskCat Nat) @(Yon.YonedaObj Fun.HaskCat Nat) yRep yRep of
                Yon.MkEqS (Fun.MkEqMor (Fun.MkHaskCatEq eq)) -> case eq two of Refl -> True
        yFFOk =
            case Yon.yonedaFullAndFaithful @Fun.HaskCat of
                Fun.MkFullAndFaithful (Fun.MkIsFull fullFn) (Fun.MkIsFaithful faithFn) ->
                    let fullOk = case fullFn @Nat @Nat yRep of
                            Fun.MkFullPreimage withPre ->
                                withPre
                                    ( \_ (Fun.MkEqMor (Yon.MkPShEq eq)) ->
                                        case eq @Nat mId of
                                            Yon.MkEqS (Fun.MkEqMor (Fun.MkHaskCatEq hEq)) -> case hEq two of Refl -> True
                                    )
                        faithOk = case faithFn mId mId Fun.eqRefl of
                            Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq two of Refl -> True
                     in fullOk && faithOk
        yReflectsOk =
            let pshIso = Fun.genCatIsoRefl @(Yon.PSh Fun.HaskCat) @(Yon.YonedaObj Fun.HaskCat Nat)
             in case Yon.yonedaReflectsIso @Fun.HaskCat pshIso of
                    Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso (Fun.MkEqMor (Fun.MkHaskCatEq l)) (Fun.MkEqMor (Fun.MkHaskCatEq r))))) ->
                        case (l two, r two) of (Refl, Refl) -> True
        yPreorderOk =
            let dF2 :: Fun.Dict (Fun.GenFunctor (Yon.YonedaObj (PreorderMor LE) (Succ Zero)) (Fun.OpCat (PreorderMor LE)) Yon.SetoidHom)
                dF2 = Fun.Dict
                dC2 :: Fun.Dict (Fun.CatObj (PreorderMor LE) (Succ Zero))
                dC2 = Fun.Dict
             in case withYonedaToFrom @(PreorderMor LE) @(Succ Zero) @(Yon.YonedaObj (PreorderMor LE) (Succ Zero)) dF2 dC2 PreId of
                Yon.MkEqS (Fun.MkEqMor MkThinEq) -> True
     in yToFromOk && yFromToOk && yNatObjOk && yNatPshOk && yFFOk && yReflectsOk && yPreorderOk

checkAdjunctions :: Bool
checkAdjunctions =
    let two = Succ (Succ Zero)
        pTrueTwo :: (Bool, Nat)
        pTrueTwo = (True, two)
        pFalseTwo :: (Bool, Nat)
        pFalseTwo = (False, two)
        sfTwo :: Yon.SetoidFun Bool (Yon.DiscreteSetoid Nat)
        sfTwo = Yon.SFConst two
        curryAdj = Adj.curryAdjunction @Bool
        curryHom = Adj.adjunctionToHomAdj curryAdj
        curryBack = Adj.homAdjToAdjunction curryHom
        curryOk =
            case curryAdj of
                Adj.MkAdjunction _ _ zig zag ->
                    ( case zig @(Yon.DiscreteSetoid Nat) of
                        Fun.MkEqMor (Yon.MkSetoidHomEq eq) -> case eq pTrueTwo of
                            Yon.MkEqS (Yon.MkProdSetoidEq (Yon.MkEqS Refl) (Yon.MkEqS Refl)) -> True
                    )
                        && ( case zag @(Yon.DiscreteSetoid Nat) of
                                Fun.MkEqMor (Yon.MkSetoidHomEq eq) -> case eq sfTwo of
                                    Yon.MkEqS (Yon.MkSetoidFunEq feq) -> case feq False of
                                        Yon.MkEqS Refl -> True
                           )
        curryRoundTripOk =
            case curryBack of
                Adj.MkAdjunction _ _ zig _ ->
                    case zig @(Yon.DiscreteSetoid Nat) of
                        Fun.MkEqMor (Yon.MkSetoidHomEq eq) -> case eq pFalseTwo of
                            Yon.MkEqS (Yon.MkProdSetoidEq (Yon.MkEqS Refl) (Yon.MkEqS Refl)) -> True
        galoisAdj = Adj.minusPlusGalois @(Succ (Succ Zero))
        galoisHom = Adj.adjunctionToHomAdj galoisAdj
        galoisOk =
            case galoisAdj of
                Adj.MkAdjunction _ _ zig zag ->
                    (case zig @(Succ (Succ (Succ Zero))) of Fun.MkEqMor MkThinEq -> True)
                        && (case zag @(Succ Zero) of Fun.MkEqMor MkThinEq -> True)
        galoisCompOk =
            case Adj.compAdjunction galoisAdj galoisAdj of
                Adj.MkAdjunction _ _ zig zag ->
                    (case zig @Zero of Fun.MkEqMor MkThinEq -> True)
                        && (case zag @Zero of Fun.MkEqMor MkThinEq -> True)
        uniqRightOk =
            case Adj.rightAdjointUnique curryAdj curryAdj of
                Fun.MkGenNatIso _ _ isoAt ->
                    case isoAt @(Yon.DiscreteSetoid Nat) of
                        Fun.MkIsGenCatIso (Fun.MkEqMor (Yon.MkSetoidHomEq l)) _ ->
                            case l sfTwo of
                                Yon.MkEqS (Yon.MkSetoidFunEq feq) -> case feq True of Yon.MkEqS Refl -> True
        uniqLeftOk =
            case Adj.leftAdjointUnique galoisAdj galoisAdj of
                Fun.MkGenNatIso _ _ isoAt ->
                    case isoAt @(Succ Zero) of
                        Fun.MkIsGenCatIso (Fun.MkEqMor MkThinEq) (Fun.MkEqMor MkThinEq) -> True
        galoisHomOk =
            let gMor :: Adj.NatLECat (Succ (Succ Zero)) (Succ (Succ Zero))
                gMor = Adj.MkNatLECat (Adj.SSucc (Adj.SSucc Adj.SZero)) (Adj.SSucc (Adj.SSucc Adj.SZero)) (PreStep (LESucc (LESucc LEZero)))
             in case galoisHom of
                    Adj.MkHomAdjunction _ _ _ _ toFrom _ _ _ ->
                        case toFrom @(Succ (Succ Zero)) @Zero gMor of
                            Fun.MkEqMor MkThinEq -> True
     in curryOk && curryRoundTripOk && galoisOk && galoisCompOk && uniqRightOk && uniqLeftOk && galoisHomOk

checkMonads :: Bool
checkMonads =
    let two = Succ (Succ Zero)
        three = Succ two
        sfTwo :: Yon.SetoidFun Bool (Yon.DiscreteSetoid Nat)
        sfTwo = Yon.SFConst two
        sfPairTwo :: Yon.SetoidFun Bool (Yon.ProdSetoid (Yon.DiscreteSetoid Bool) (Yon.DiscreteSetoid Nat))
        sfPairTwo = Yon.SFConst (True, two)
        -- Showcase: "A monad is a monoid in the category of endofunctors!"
        idEndoOk =
            case Mon.idMonoidInEndo @Fun.HaskCat of
                Mon.MkEndoMonoid (Mon.MkMonoidObject _ _ lLaw rLaw aLaw) _ _ ->
                    ( case lLaw of
                        Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                            Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case hEq two of Refl -> True
                    )
                        && ( case rLaw of
                                Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                                    Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case hEq two of Refl -> True
                           )
                        && ( case aLaw of
                                Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                                    Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case hEq two of Refl -> True
                           )
        maybeEndoOk =
            let mNothing :: Maybe Nat
                mNothing = Nothing
             in case Mon.maybeMonoidInEndo of
                    Mon.MkEndoMonoid (Mon.MkMonoidObject _ _ lLaw rLaw aLaw) _ _ ->
                        ( case lLaw of
                            Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                                Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case (hEq mNothing, hEq (Just two)) of (Refl, Refl) -> True
                        )
                        && ( case rLaw of
                                Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                                    Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case hEq (Just two) of Refl -> True
                           )
                        && ( case aLaw of
                                Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                                    Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case hEq (Just (Just (Just two))) of Refl -> True
                           )
        listEndoOk =
            case Mon.listMonoidInEndo of
                Mon.MkEndoMonoid (Mon.MkMonoidObject _ _ lLaw rLaw aLaw) _ _ ->
                    ( case lLaw of
                        Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                            Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case hEq [two, three] of Refl -> True
                    )
                        && ( case rLaw of
                                Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                                    Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case hEq [two, three] of Refl -> True
                           )
                        && ( case aLaw of
                                Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @Nat of
                                    Fun.MkEqMor (Fun.MkHaskCatEq hEq) -> case hEq [[[Zero], [two]], [[three]]] of Refl -> True
                           )
        readerEndoOk =
            case Mon.readerMonoidInEndo @Bool of
                Mon.MkEndoMonoid (Mon.MkMonoidObject _ _ lLaw rLaw _) _ _ ->
                    ( case lLaw of
                        Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @(Yon.DiscreteSetoid Nat) of
                            Fun.MkEqMor (Yon.MkSetoidHomEq sEq) -> case sEq sfTwo of
                                Yon.MkEqS (Yon.MkSetoidFunEq fEq) -> case fEq True of Yon.MkEqS Refl -> True
                    )
                        && ( case rLaw of
                                Fun.MkEqMor (Mon.MkEndoCatEq eq) -> case eq @(Yon.DiscreteSetoid Nat) of
                                    Fun.MkEqMor (Yon.MkSetoidHomEq sEq) -> case sEq sfTwo of
                                        Yon.MkEqS (Yon.MkSetoidFunEq fEq) -> case fEq False of Yon.MkEqS Refl -> True
                           )
        -- Two-way correspondence and round-trip proofs
        roundTripOk =
            let mViaEndo = Mon.endoMonoidToMonad Mon.listMonoidInEndo
                rtMonad = Mon.monadRoundTrip @Nat Mon.maybeMonad
                backAndRtOk =
                    case Mon.maybeMonoidInEndo of
                        Mon.MkEndoMonoid mo _ _ ->
                            ( case Mon.monoidInEndofunctorsToMonad mo of
                                Mon.MkCatMonad _ _ lLaw _ _ -> case lLaw @Nat of
                                    Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq (Just two) of Refl -> True
                            )
                                && ( case Mon.monoidRoundTrip @Nat mo of
                                        (Fun.MkEqMor (Fun.MkHaskCatEq h1), Fun.MkEqMor (Fun.MkHaskCatEq h2)) ->
                                            case (h1 two, h2 (Just (Just two))) of (Refl, Refl) -> True
                                   )
             in backAndRtOk
                    && ( case mViaEndo of
                            Mon.MkCatMonad _ _ _ rLaw _ -> case rLaw @Nat of
                                Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq [two] of Refl -> True
                       )
                    && ( case rtMonad of
                            (Fun.MkEqMor (Fun.MkHaskCatEq e1), Fun.MkEqMor (Fun.MkHaskCatEq e2)) ->
                                case (e1 two, e2 (Just (Just two))) of (Refl, Refl) -> True
                       )
        -- Monad from adjunctions (currying -> state, Galois -> closure operator)
        adjMonadOk =
            let mCurry = Mon.adjunctionToMonad (Adj.curryAdjunction @Bool)
                mGalois = Mon.adjunctionToMonad (Adj.minusPlusGalois @(Succ Zero))
             in ( case mCurry of
                    Mon.MkCatMonad _ _ lLaw _ _ -> case lLaw @(Yon.DiscreteSetoid Nat) of
                        Fun.MkEqMor (Yon.MkSetoidHomEq eq) -> case eq sfPairTwo of
                            Yon.MkEqS (Yon.MkSetoidFunEq fEq) -> case fEq True of
                                Yon.MkEqS (Yon.MkProdSetoidEq (Yon.MkEqS Refl) (Yon.MkEqS Refl)) -> True
                )
                    && ( case mGalois of
                            Mon.MkCatMonad _ _ lLaw rLaw aLaw ->
                                case (lLaw @Zero, rLaw @Zero, aLaw @Zero) of
                                    (Fun.MkEqMor MkThinEq, Fun.MkEqMor MkThinEq, Fun.MkEqMor MkThinEq) -> True
                       )
        -- Kleisli and Eilenberg-Moore adjunctions
        kleisliOk =
            case Mon.kleisliAdjunction @Fun.HaskCat @Fun.HaskMaybeF @Mon.MaybeEtaNT @Mon.MaybeMuNT of
                Adj.MkAdjunction _ _ zig zag ->
                    ( case zig @Nat of
                        Fun.MkEqMor (Mon.MkKleisliEq (Fun.MkEqMor (Fun.MkHaskCatEq eq))) -> case eq two of Refl -> True
                    )
                        && ( case zag @Nat of
                                Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq (Just two) of Refl -> True
                           )
        emOk =
            case Mon.emAdjunction @Fun.HaskCat @Fun.HaskListF @Mon.ListEtaNT @Mon.ListMuNT of
                Adj.MkAdjunction _ _ zig zag ->
                    ( case zig @Nat of
                        Fun.MkEqMor (Mon.MkEMCatEq (Fun.MkEqMor (Fun.MkHaskCatEq eq))) -> case eq [two] of Refl -> True
                    )
                        && ( case zag @(Mon.FreeEMAlg Fun.HaskCat Fun.HaskListF Mon.ListMuNT Nat) of
                                Fun.MkEqMor (Fun.MkHaskCatEq eq) -> case eq [two, three] of Refl -> True
                           )
        comonadOk =
            case Mon.pairComonad @Bool of
                Mon.MkCatComonad _ _ lLaw rLaw aLaw ->
                    case (lLaw @Nat, rLaw @Nat, aLaw @Nat) of
                        (Fun.MkEqMor (Fun.MkHaskCatEq l), Fun.MkEqMor (Fun.MkHaskCatEq r), Fun.MkEqMor (Fun.MkHaskCatEq a)) ->
                            case (l (True, two), r (True, two), a (True, two)) of (Refl, Refl, Refl) -> True
     in idEndoOk && maybeEndoOk && listEndoOk && readerEndoOk && roundTripOk && adjMonadOk && kleisliOk && emOk && comonadOk

checkLimits :: Bool
checkLimits =
    let two = Succ (Succ Zero)
        three = Succ two
        -- HaskCat limits & colimits + uniqueness / symmetry / associativity isos
        haskLimOk =
            let termIso = Lim.terminalUnique Lim.haskTerminal Lim.haskTerminal
                initIso = Lim.initialUnique Lim.haskInitial Lim.haskInitial
                prodSymI = Lim.productSymIso (Lim.haskProduct @Nat @Bool) (Lim.haskProduct @Bool @Nat)
                prodAssocI =
                    Lim.productAssocIso
                        (Lim.haskProduct @Nat @Bool)
                        (Lim.haskProduct @Bool @Nat)
                        (Lim.haskProduct @(Nat, Bool) @Nat)
                        (Lim.haskProduct @Nat @(Bool, Nat))
                copSymI = Lim.coproductSymIso (Lim.haskCoproduct @Nat @Bool) (Lim.haskCoproduct @Bool @Nat)
             in ( case termIso of
                    Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso (Fun.MkEqMor (Fun.MkHaskCatEq l)) _))) ->
                        case l () of Refl -> True
                )
                    && ( case initIso of
                            Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso _ _))) -> True
                       )
                    && ( case prodSymI of
                            Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso (Fun.MkEqMor (Fun.MkHaskCatEq l)) (Fun.MkEqMor (Fun.MkHaskCatEq r))))) ->
                                case (l (two, True), r (False, three)) of (Refl, Refl) -> True
                       )
                    && ( case prodAssocI of
                            Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso (Fun.MkEqMor (Fun.MkHaskCatEq l)) (Fun.MkEqMor (Fun.MkHaskCatEq r))))) ->
                                case (l ((two, True), three), r (two, (False, three))) of (Refl, Refl) -> True
                       )
                    && ( case copSymI of
                            Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso (Fun.MkEqMor (Fun.MkHaskCatEq l)) (Fun.MkEqMor (Fun.MkHaskCatEq r))))) ->
                                case (l (Left two), l (Right True), r (Left False), r (Right three)) of
                                    (Refl, Refl, Refl, Refl) -> True
                       )
        -- SetoidHom finite limits (terminal, product, equalizer, pullback) + pullback pasting + RAPL on curryAdjunction
        setoidLimOk =
            let curryAdj = Adj.curryAdjunction @Bool
                termPresOk =
                    case Lim.rightAdjointPreservesTerminal curryAdj Lim.setoidTerminal of
                        Lim.MkTerminal termU -> case termU @(Yon.DiscreteSetoid Nat) of
                            Lim.MkTerminalMor (Reveal u Refl) uniq ->
                                case uniq u of
                                    Fun.MkEqMor (Yon.MkSetoidHomEq eq) -> case eq two of
                                        Yon.MkEqS (Yon.MkSetoidFunEq fEq) -> case fEq True of
                                            Yon.MkEqS Refl -> True
                prodPresOk =
                    case Lim.setoidProduct @(Yon.DiscreteSetoid Nat) @(Yon.DiscreteSetoid Bool) of
                        Lim.MkBinProductAt prodS ->
                            case Lim.rightAdjointPreservesProduct curryAdj prodS of
                                Lim.MkBinProduct (Reveal _ Refl) (Reveal _ Refl) _ -> True
                eqElem2 :: Lim.EqElemS (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Nat) Yon.SetoidId Yon.SetoidId
                eqElem2 = Lim.MkEqElemS (Reveal two Refl) (Yon.MkEqS Refl)
                eqOk =
                    case Lim.setoidEqualizer (Yon.SetoidId @(Yon.DiscreteSetoid Nat)) (Yon.SetoidId @(Yon.DiscreteSetoid Nat)) of
                        Lim.MkEqualizerAt eqS ->
                            case Lim.equalizerUnique eqS eqS of
                                Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso (Fun.MkEqMor (Yon.MkSetoidHomEq l)) _))) ->
                                    case l eqElem2 of
                                        Yon.MkEqS (Yon.MkEqS Refl) -> True
                pbElem2 :: Lim.PbElemS (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Nat) Yon.SetoidId Yon.SetoidId
                pbElem2 = Lim.MkPbElemS (Reveal two Refl) (Reveal two Refl) (Yon.MkEqS Refl)
                pbOk =
                    case Lim.setoidPullback (Yon.SetoidId @(Yon.DiscreteSetoid Nat)) (Yon.SetoidId @(Yon.DiscreteSetoid Nat)) of
                        Lim.MkPullbackAt pbS ->
                            let uniqOk = case Lim.pullbackUnique pbS pbS of
                                    Fun.MkGenCatIso (Pair _ (Pair _ (Fun.MkIsGenCatIso (Fun.MkEqMor (Yon.MkSetoidHomEq l)) _))) ->
                                        case l pbElem2 of
                                            Yon.MkEqS (Lim.MkPbElemSEq (Yon.MkEqS Refl) (Yon.MkEqS Refl)) -> True
                                raplPbOk = case Lim.rightAdjointPreservesPullback curryAdj Yon.SetoidId Yon.SetoidId pbS of
                                    Lim.MkPullback (Reveal _ Refl) (Reveal _ Refl) _ _ -> True
                                -- Pullback pasting lemma (forward & converse) on two copies of pbS
                                pastingOk =
                                    let sId :: Yon.SetoidHom (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Nat)
                                        sId = Yon.SetoidId
                                     in case pbS of
                                            Lim.MkPullback (Reveal p1 Refl) (Reveal _ Refl) _ _ ->
                                                case Lim.setoidPullback sId p1 of
                                                    Lim.MkPullbackAt pbL ->
                                                        let pbOuter = Lim.pullbackPasting sId Yon.SetoidId Yon.SetoidId pbL pbS
                                                         in case pbL of
                                                                Lim.MkPullback _ (Reveal u Refl) sqL _ ->
                                                                    case Lim.pullbackPastingConverse sId Yon.SetoidId Yon.SetoidId u sqL pbS pbOuter of
                                                                        Lim.MkPullback (Reveal _ Refl) (Reveal _ Refl) _ _ -> True
                             in uniqOk && raplPbOk && pastingOk
             in termPresOk && prodPresOk && eqOk && pbOk
        -- PreorderMor LE limits & colimits + LAPC on Kleisli adjunction
        natLimOk =
            let initOk = case Lim.natInitial of
                    Lim.MkInitial initU -> case initU @(Succ (Succ Zero)) of
                        Lim.MkInitialMor (Reveal _ Refl) _ -> True
                meetOk = case Lim.natMeetProduct @(Succ (Succ Zero)) @(Succ Zero) of
                    Lim.MkBinProduct (Reveal _ Refl) (Reveal _ Refl) _ -> True
                joinOk = case Lim.natJoinCoproduct @(Succ (Succ Zero)) @(Succ Zero) of
                    Lim.MkBinCoproduct (Reveal _ Refl) (Reveal _ Refl) _ -> True
                lapcOk =
                    let kAdj = Mon.kleisliAdjunction @Fun.HaskCat @Fun.HaskMaybeF @Mon.MaybeEtaNT @Mon.MaybeMuNT
                     in ( case Lim.leftAdjointPreservesInitial kAdj Lim.haskInitial of
                            Lim.MkInitial initU -> case initU @Nat of
                                Lim.MkInitialMor (Reveal _ Refl) _ -> True
                        )
                            && ( case Lim.leftAdjointPreservesCoproduct kAdj (Lim.haskCoproduct @Nat @Bool) of
                                    Lim.MkBinCoproduct (Reveal _ Refl) (Reveal _ Refl) _ -> True
                               )
             in initOk && meetOk && joinOk && lapcOk
        voidOk = case (Lim.haskInitial :: Lim.Initial Fun.HaskCat Void) of
            Lim.MkInitial _ -> True
     in haskLimOk && setoidLimOk && natLimOk && voidOk && checkRaplGeneralLimit

-- 2-object discrete index category for testing general rightAdjointPreservesLimit
data TwoIdx = IdxL | IdxR

data STwoIdx (i :: TwoIdx) where
    SIdxL :: STwoIdx 'IdxL
    SIdxR :: STwoIdx 'IdxR

class KnownTwoIdx (i :: TwoIdx) where
    twoIdxSing :: STwoIdx i

instance KnownTwoIdx 'IdxL where
    twoIdxSing = SIdxL

instance KnownTwoIdx 'IdxR where
    twoIdxSing = SIdxR

data TwoCat (a :: TwoIdx) (b :: TwoIdx) where
    TwoIdL :: TwoCat 'IdxL 'IdxL
    TwoIdR :: TwoCat 'IdxR 'IdxR

type TwoIdOf :: forall (a :: TwoIdx) -> TwoCat a a
type family TwoIdOf a where
    TwoIdOf 'IdxL = 'TwoIdL
    TwoIdOf 'IdxR = 'TwoIdR

type instance IdMor TwoCat a = TwoIdOf a
type instance CompMor TwoCat _ _ _ 'TwoIdL 'TwoIdL = 'TwoIdL
type instance CompMor TwoCat _ _ _ 'TwoIdR 'TwoIdR = 'TwoIdR
type instance MorEq TwoCat a b f g = (f :~: g)
type instance Fun.CatObj TwoCat i = KnownTwoIdx i

instance Fun.GenCat TwoCat where
    idSpec @a = case twoIdxSing @a of
        SIdxL -> Reveal TwoIdL Refl
        SIdxR -> Reveal TwoIdR Refl
    compSpec TwoIdL TwoIdL = Reveal TwoIdL Refl
    compSpec TwoIdR TwoIdR = Reveal TwoIdR Refl
    eqRefl = Fun.MkEqMor Refl
    eqSym (Fun.MkEqMor Refl) = Fun.MkEqMor Refl
    eqTrans (Fun.MkEqMor Refl) (Fun.MkEqMor Refl) = Fun.MkEqMor Refl
    compCong TwoIdL TwoIdL TwoIdL TwoIdL (Fun.MkEqMor Refl) (Fun.MkEqMor Refl) = Fun.MkEqMor Refl
    compCong TwoIdR TwoIdR TwoIdR TwoIdR (Fun.MkEqMor Refl) (Fun.MkEqMor Refl) = Fun.MkEqMor Refl
    idLeftE TwoIdL = Fun.MkEqMor Refl
    idLeftE TwoIdR = Fun.MkEqMor Refl
    idRightE TwoIdL = Fun.MkEqMor Refl
    idRightE TwoIdR = Fun.MkEqMor Refl
    compAssocE TwoIdL TwoIdL TwoIdL = Fun.MkEqMor Refl
    compAssocE TwoIdR TwoIdR TwoIdR = Fun.MkEqMor Refl

data PairDiag

type family PairDiagObj (i :: TwoIdx) :: Type where
    PairDiagObj 'IdxL = Yon.DiscreteSetoid Nat
    PairDiagObj 'IdxR = Yon.DiscreteSetoid Bool

type instance Fun.FObj PairDiag i = PairDiagObj i
type instance Fun.FMap PairDiag TwoCat Yon.SetoidHom 'IdxL 'IdxL 'TwoIdL = Yon.SetoidId
type instance Fun.FMap PairDiag TwoCat Yon.SetoidHom 'IdxR 'IdxR 'TwoIdR = Yon.SetoidId
type instance Fun.FunctorExtra PairDiag TwoCat Yon.SetoidHom = ()

instance Fun.GenFunctor PairDiag TwoCat Yon.SetoidHom where
    fExtraDict = Fun.Dict
    fObjDict @i = case twoIdxSing @i of
        SIdxL -> Fun.Dict
        SIdxR -> Fun.Dict
    fMapSpec TwoIdL = Fun.idSpec @_ @Yon.SetoidHom
    fMapSpec TwoIdR = Fun.idSpec @_ @Yon.SetoidHom
    fMapCong TwoIdL TwoIdL (Fun.MkEqMor Refl) = Fun.eqRefl
    fMapCong TwoIdR TwoIdR (Fun.MkEqMor Refl) = Fun.eqRefl
    fMapId @a = case twoIdxSing @a of
        SIdxL -> Fun.eqRefl
        SIdxR -> Fun.eqRefl
    fMapComp TwoIdL TwoIdL = case Fun.idSpec @_ @Yon.SetoidHom of
        Reveal idX Refl -> Fun.eqSym (Fun.idLeftE idX)
    fMapComp TwoIdR TwoIdR = case Fun.idSpec @_ @Yon.SetoidHom of
        Reveal idX Refl -> Fun.eqSym (Fun.idLeftE idX)

data PairLimTag
    (p1 :: Yon.SetoidHom (Yon.ProdSetoid (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Bool)) (Yon.DiscreteSetoid Nat))
    (p2 :: Yon.SetoidHom (Yon.ProdSetoid (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Bool)) (Yon.DiscreteSetoid Bool))

type instance Lim.ConeApex (PairLimTag _ _) = Yon.ProdSetoid (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Bool)

type PairLimLeg ::
    Yon.SetoidHom (Yon.ProdSetoid (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Bool)) (Yon.DiscreteSetoid Nat) ->
    Yon.SetoidHom (Yon.ProdSetoid (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Bool)) (Yon.DiscreteSetoid Bool) ->
    forall (j :: TwoIdx) ->
    Yon.SetoidHom (Yon.ProdSetoid (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Bool)) (PairDiagObj j)
type family PairLimLeg p1 p2 j where
    PairLimLeg p1 _ 'IdxL = p1
    PairLimLeg _ p2 'IdxR = p2

type instance Lim.ConeLeg (PairLimTag p1 p2) TwoCat Yon.SetoidHom PairDiag j = PairLimLeg p1 p2 j

-- Exercise rightAdjointPreservesLimit on a nontrivial 2-object diagram in SetoidHom,
-- checking both mediator factorization at every vertex and mediator uniqueness.
checkRaplGeneralLimit :: Bool
checkRaplGeneralLimit =
    case Lim.setoidProduct @(Yon.DiscreteSetoid Nat) @(Yon.DiscreteSetoid Bool) of
        Lim.MkBinProductAt (Lim.MkBinProduct (Reveal p1 Refl) (Reveal p2 Refl) prodUniv) ->
            let pairCone :: Lim.Cone TwoCat Yon.SetoidHom PairDiag (PairLimTag p1 p2)
                pairCone =
                    Lim.MkCone
                        ( \ @j -> case twoIdxSing @j of
                            SIdxL -> Reveal p1 Refl
                            SIdxR -> Reveal p2 Refl
                        )
                        ( \ @_ @_ k -> case k of
                            TwoIdL -> Fun.idLeftE p1
                            TwoIdR -> Fun.idLeftE p2
                        )
                pairLim :: Lim.IsLimit TwoCat Yon.SetoidHom PairDiag (PairLimTag p1 p2)
                pairLim =
                    Lim.MkIsLimit
                        pairCone
                        ( \ @_ (Lim.MkCone cLeg _) ->
                            case cLeg @'IdxL of
                                Reveal c1 Refl -> case cLeg @'IdxR of
                                    Reveal c2 Refl ->
                                        case prodUniv c1 c2 of
                                            Lim.MkProductMediator (Reveal u Refl) eq1 eq2 uniq ->
                                                Lim.MkConeMediator
                                                    (Reveal u Refl)
                                                    ( \ @j -> case twoIdxSing @j of
                                                        SIdxL -> eq1
                                                        SIdxR -> eq2
                                                    )
                                                    (\v eqV -> uniq v (eqV @'IdxL) (eqV @'IdxR))
                        )
                raplLim = Lim.rightAdjointPreservesLimit (Adj.curryAdjunction @Bool) pairLim
                testPair :: Yon.SetoidFun Bool (Yon.ProdSetoid (Yon.DiscreteSetoid Nat) (Yon.DiscreteSetoid Bool))
                testPair = Yon.SFConst (Succ Zero, True)
             in case raplLim of
                    Lim.MkIsLimit raplCone@(Lim.MkCone rLeg _) raplUniv ->
                        case raplUniv raplCone of
                            Lim.MkConeMediator (Reveal _ Refl) fact uniq ->
                                let factLOk = case fact @'IdxL of
                                        Fun.MkEqMor (Yon.MkSetoidHomEq eqL) ->
                                            case eqL testPair of
                                                Yon.MkEqS (Yon.MkSetoidFunEq fEq) ->
                                                    case fEq True of Yon.MkEqS Refl -> True
                                    factROk = case fact @'IdxR of
                                        Fun.MkEqMor (Yon.MkSetoidHomEq eqR) ->
                                            case eqR testPair of
                                                Yon.MkEqS (Yon.MkSetoidFunEq fEq) ->
                                                    case fEq False of Yon.MkEqS Refl -> True
                                    uniqOk =
                                        case uniq
                                            Yon.SetoidId
                                            ( \ @j -> case twoIdxSing @j of
                                                SIdxL -> case rLeg @'IdxL of Reveal rl Refl -> Fun.idRightE rl
                                                SIdxR -> case rLeg @'IdxR of Reveal rr Refl -> Fun.idRightE rr
                                            ) of
                                            Fun.MkEqMor (Yon.MkSetoidHomEq eqU) ->
                                                case eqU testPair of
                                                    Yon.MkEqS (Yon.MkSetoidFunEq fEq) ->
                                                        case fEq True of
                                                            Yon.MkEqS (Yon.MkProdSetoidEq (Yon.MkEqS Refl) (Yon.MkEqS Refl)) -> True
                                 in factLOk && factROk && uniqOk

checkCategoryTheory :: Bool
checkCategoryTheory =
    checkFunctors && checkYoneda && checkAdjunctions && checkMonads && checkLimits
