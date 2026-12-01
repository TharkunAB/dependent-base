{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

module Main (main) where

import Data.Algebra.Dependent qualified as Alg
import Data.Category.Dependent qualified as Cat
import Data.Decision (Dec (..))
import Data.Iso.Dependent qualified as Iso
import Data.List.NonEmpty.Dependent (NonEmpty (..))
import Data.Nat.Dependent (LE (..), Nat (..), plus (..))
import Data.Nat.Order.Dependent qualified as NatOrd
import Data.Relation.Dependent qualified as Rel
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import Prelude

checkIso :: Bool
checkIso =
    let iPair = Iso.isoCongPair (Iso.prodCommIso @Nat @Bool) (Iso.sumCommIso @Nat @Bool)
        iMaybe = Iso.isoCongMaybe (Iso.prodCommIso @Nat @Bool)
        iList = Iso.isoCongList (Iso.prodCommIso @Nat @Bool)
        iVec = Iso.isoCongVec @_ @_ @(Succ (Succ Zero)) (Iso.prodCommIso @Nat @Bool)
        v = VCons (Zero, True) (VCons (Succ Zero, False) VNil)
     in Iso.isoFrom iPair (Iso.isoTo iPair ((Zero, True), Left Zero)) == ((Zero, True), Left Zero)
            && Iso.isoFrom iMaybe (Iso.isoTo iMaybe (Just (Zero, True))) == Just (Zero, True)
            && Iso.isoFrom iList (Iso.isoTo iList [(Zero, True)]) == [(Zero, True)]
            && Iso.isoFrom iVec (Iso.isoTo iVec v) == v
            && ( case Iso.sumZeroRIso @Nat of
                    Iso.MkIso t1 from1 gf fg -> case (gf (Left Zero), fg Zero) of
                        (Refl, Refl) -> t1 (from1 Zero) == Zero
               )
            && ( case Iso.sumDistribProd @Nat @Bool @Nat of
                    Iso.MkEmbed t2 from2 rt -> case rt (Left (Zero, True)) of
                        Refl -> from2 (t2 (Right Zero)) == Right Zero
               )

checkRelation :: Bool
checkRelation =
    let two = Succ (Succ Zero)
        three = Succ two
     in (case Rel.compareNatRefl two of Refl -> True)
            && (case Rel.compareNatEq two two Refl of Refl -> True)
            && (case Rel.leTotal two three of Left _ -> True; Right _ -> False)
            && (case Rel.leibnizToEq (Rel.leibnizSym (Rel.eqToLeibniz (Refl :: Zero :~: Zero))) of Refl -> True)
            && ( case Rel.natIsTotalOrder of
                    Rel.MkIsTotalOrder r _ fl tr ->
                        case (r two, fl two three Refl, tr Zero two three Refl Refl) of
                            (Refl, Refl, Refl) -> True
               )
            && ( case Rel.natTotalOrder of
                    Rel.MkTotalOrder decCmp (Rel.MkIsTotalOrder r _ fl _) ->
                        Rel.ordWToOrdering (decCmp two two) == EQ
                            && case (r two, fl two three Refl) of
                                (Refl, Refl) -> True
               )
            && ( case Rel.boolTotalOrder of
                    Rel.MkTotalOrder decCmp (Rel.MkIsTotalOrder r _ fl _) ->
                        Rel.ordWToOrdering (decCmp True True) == EQ
                            && case (r True, fl False True Refl) of
                                (Refl, Refl) -> True
               )
            && ( case Rel.orderingIsTotalOrder of
                    Rel.MkIsTotalOrder r _ fl tr ->
                        case (r EQ, fl LT GT Refl, tr LT EQ GT Refl Refl) of
                            (Refl, Refl, Refl) -> True
               )
            && ( case Rel.orderingTotalOrder of
                    Rel.MkTotalOrder decCmp (Rel.MkIsTotalOrder r _ fl _) ->
                        Rel.ordWToOrdering (decCmp EQ EQ) == EQ
                            && case (r EQ, fl LT GT Refl) of
                                (Refl, Refl) -> True
               )

checkAlgebra :: Bool
checkAlgebra =
    let two = Succ (Succ Zero)
        three = Succ two
     in ( case Alg.natSemiring of
            Alg.MkSemiring evalAdd _ evalMul _ (Alg.MkIsSemiring _ _ dl dr _ _) ->
                (case evalAdd Zero two of Reveal r _ -> r == two)
                    && (case evalMul (Succ Zero) two of Reveal r _ -> r == two)
                    && case (dl two three two, dr two three two) of (Refl, Refl) -> True
        )
            && ( case Alg.sizeMonoidHom @Nat of
                    Alg.MkMonoidHom u op ->
                        case (u, op [Zero] [two, three]) of (Refl, Refl) -> True
               )
            && ( case Alg.monoidUnitUnique @plus Zero Zero (\_ -> Refl) (\m -> case Alg.natPlusIsMonoid of Alg.MkIsMonoid _ _ r -> r m) of
                    Refl -> True
               )
            && ( case Alg.natPlusCommMonoid of
                    Alg.MkCommutativeMonoid evalOp _ (Alg.MkIsCommutativeMonoid (Alg.MkIsMonoid (Alg.MkIsSemigroup a) _ _) c) ->
                        (case evalOp Zero two of Reveal r _ -> r == two)
                            && case Alg.commSwapMiddle evalOp a c Zero two three Zero of Refl -> True
               )
            && ( case Alg.foldrOpAppend plus Zero Alg.natPlusIsMonoid [two] [three] of
                    Refl -> True
               )
            && ( case Alg.nonEmptyAppendSemigroup @Nat of
                    Alg.MkSemigroup evalOp (Alg.MkIsSemigroup a) ->
                        (case evalOp (Zero :| []) (two :| []) of Reveal r _ -> r == (Zero :| [two]))
                            && case a (Zero :| []) (two :| []) (three :| []) of Refl -> True
               )

checkCategory :: Bool
checkCategory =
    let two = Succ (Succ Zero)
        three = Succ two
        hSucc = Cat.idHask @Nat
        hAdd2 = Cat.MkHask (plus two)
        opSucc = Cat.MkOp hSucc
        d0 = Cat.MkDiscrete (Refl :: Zero :~: Zero)
        p1 :: Cat.PreorderMor LE (Succ Zero) (Succ (Succ Zero))
        p1 = Cat.PreStep (LESucc LEZero)
        p2 :: Cat.PreorderMor LE Zero (Succ Zero)
        p2 = Cat.PreStep LEZero
        p0 :: Cat.PreorderMor LE Zero Zero
        p0 = Cat.PreId
     in (case Cat.idLeft hSucc of Cat.MkHaskEq eq -> case eq two of Refl -> True)
            && (case Cat.idRight hSucc of Cat.MkHaskEq eq -> case eq two of Refl -> True)
            && (case Cat.compAssoc hSucc hAdd2 hSucc of Cat.MkHaskEq eq -> case eq three of Refl -> True)
            && (case Cat.idLeft opSucc of Cat.MkOpEq (Cat.MkHaskEq eq) -> case eq two of Refl -> True)
            && (case Cat.idLeft d0 of Refl -> True)
            && (case Cat.compAssoc p1 p2 p0 of Cat.MkThinEq -> True)
            && ( case Cat.maybeFunctor of
                    Cat.MkIsFunctor _ fid fcomp ->
                        case (fid (Just two), fcomp @Nat @Nat @Nat @Succ @(plus two) (Just Zero)) of (Refl, Refl) -> True
               )
            && ( case Cat.listFunctor of
                    Cat.MkIsFunctor _ fid fcomp ->
                        case (fid [two, three], fcomp @Nat @Nat @Nat @Succ @(plus two) [Zero, two]) of (Refl, Refl) -> True
               )
            && ( case Cat.vecFunctor @(Succ Zero) of
                    Cat.MkIsFunctor _ fid fcomp ->
                        case (fid (Cat.MkFlipVec (VCons two VNil)), fcomp @Nat @Nat @Nat @Succ @(plus two) (Cat.MkFlipVec (VCons Zero VNil))) of
                            (Refl, Refl) -> True
               )
            && (case Cat.maybeToListNT of Cat.MkIsNatTrans _ nat -> case nat @Nat @Nat @Succ (Just two) of Refl -> True)
            && (case Cat.listToMaybeNT of Cat.MkIsNatTrans _ nat -> case nat @Nat @Nat @Succ [two, three] of Refl -> True)
            && (case Cat.reverseShuntNT of Cat.MkIsNatTrans _ nat -> case nat @Nat @Nat @Succ [two, three] of Refl -> True)
            && (case Cat.toListVecNT @(Succ Zero) of Cat.MkIsNatTrans _ nat -> case nat @Nat @Nat @Succ (Cat.MkFlipVec (VCons two VNil)) of Refl -> True)

checkNatOrder :: Bool
checkNatOrder =
    let two = Succ (Succ Zero)
        three = Succ two
        four = Succ three
     in (case NatOrd.tri two three of NatOrd.TriLt _ -> True; _ -> False)
            && (case NatOrd.tri three two of NatOrd.TriGt k Refl _ -> k == two; _ -> False)
            && (case NatOrd.tri two two of NatOrd.TriEq Refl -> True; _ -> False)
            && (case NatOrd.dich two three of NatOrd.DichLe _ -> True; NatOrd.DichGt _ -> False)
            && (case NatOrd.dich four two of NatOrd.DichGt _ -> True; NatOrd.DichLe _ -> False)
            && (case NatOrd.decNeq two three of Yes _ -> True; No _ -> False)
            && (case NatOrd.decNeq two two of No _ -> True; Yes _ -> False)
            && (case NatOrd.addZeroL Zero (Refl :: plus Zero Zero :~: Zero) of Refl -> True)
            && (case NatOrd.addZeroR Zero (Refl :: plus Zero Zero :~: Zero) of Refl -> True)
            && ( case NatOrd.ltTrans (NatOrd.leToLtSucc (NatOrd.leRefl two)) (NatOrd.leToLtSucc (NatOrd.leRefl three)) of
                    LESucc _ -> True
               )
            && ( case NatOrd.addLe three (NatOrd.ltToLe (NatOrd.leToLtSucc (NatOrd.leRefl two))) (NatOrd.leRefl two) of
                    LESucc _ -> True
                    LEZero -> False
               )

main :: IO ()
main =
    if checkIso && checkRelation && checkAlgebra && checkCategory && checkNatOrder
        then pure ()
        else fail "dependent-math test suite failed"
