{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

module Main (main) where

import CategoryLaws (checkCategoryTheory)
import ToposLaws (checkToposTheory)
import Data.Algebra.Dependent qualified as Alg
import Data.Bool.Dependent ((||) (..))
import Data.Category.Dependent qualified as Cat
import Data.Decision (Dec (..), Not, absurd)
import Data.Fin.Dependent (Fin (..))
import Data.Iso.Dependent qualified as Iso
import Data.Lattice.FixedPoint.Dependent qualified as Lfp
import Data.Lattice.Order.Dependent qualified as LatOrd
import Data.List.Dependent (size (..))
import Data.List.Dependent.All qualified as All
import Data.List.Env.Dependent qualified as Env
import Data.List.NonEmpty.Dependent (NonEmpty (..))
import Data.List.Thinning.Dependent qualified as Thin
import Data.Nat.Dependent (LE (..), Nat (..), maxNat (..), plus (..))
import Data.Nat.Order.Dependent qualified as NatOrd
import Data.Relation.Dependent qualified as Rel
import Data.Relation.Rewriting.Dependent qualified as Rw
import Data.Relation.WellFounded.Dependent qualified as Wf
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import LatticeFixtures (
    Tier (..),
    boolSlackDown (..),
    boolSlackUp (..),
    slackTier (..),
    stepFlagsUp (..),
    stepTier (..),
 )
import Prelude hiding ((||))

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
            && ( case Cat.certifiedMaybeFunctor of
                    Cat.MkCertifiedFunctor eval fid _ ->
                        case (eval hSucc (Just two), fid (Just two)) of
                            (Reveal r Refl, Refl) -> r == Just two && Cat.certifiedFmap Cat.certifiedMaybeFunctor id (Just two) == Just two
               )
            && ( case (Cat.compCat (Cat.idCat :: Cat.ProdCat Cat.Hask Cat.Hask '(Bool, Bool) '(Bool, Bool)) (Cat.MkProdMor (Cat.MkHask not) (Cat.MkHask id))) of
                    Cat.MkProdMor _ _ -> True
                    Cat.ProdId -> False
               )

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
                    _ -> True
               )

data TierLE (x :: Tier) (y :: Tier) where
    TLLowLow :: TierLE Low Low
    TLLowMid :: TierLE Low Mid
    TLLowHigh :: TierLE Low High
    TLMidMid :: TierLE Mid Mid
    TLMidHigh :: TierLE Mid High
    TLHighHigh :: TierLE High High

tierRefl :: foreach (x :: Tier) -> TierLE x x
tierRefl Low = TLLowLow
tierRefl Mid = TLMidMid
tierRefl High = TLHighHigh

tierTrans :: forall {x :: Tier} {y :: Tier} {z :: Tier}. TierLE x y -> TierLE y z -> TierLE x z
tierTrans TLLowLow yz = yz
tierTrans TLLowMid TLMidMid = TLLowMid
tierTrans TLLowMid TLMidHigh = TLLowHigh
tierTrans TLLowHigh TLHighHigh = TLLowHigh
tierTrans TLMidMid yz = yz
tierTrans TLMidHigh TLHighHigh = TLMidHigh
tierTrans TLHighHigh TLHighHigh = TLHighHigh

tierInfl :: foreach (x :: Tier) -> TierLE x (stepTier x)
tierInfl Low = TLLowMid
tierInfl Mid = TLMidHigh
tierInfl High = TLHighHigh

tierMono :: forall {x :: Tier} {y :: Tier}. TierLE x y -> TierLE (stepTier x) (stepTier y)
tierMono TLLowLow = TLMidMid
tierMono TLLowMid = TLMidHigh
tierMono TLLowHigh = TLMidHigh
tierMono TLMidMid = TLHighHigh
tierMono TLMidHigh = TLHighHigh
tierMono TLHighHigh = TLHighHigh

tierDecEqLe :: foreach (x :: Tier) -> foreach (y :: Tier) -> TierLE x y -> Dec (x :~: y)
tierDecEqLe Low Low TLLowLow = Yes Refl
tierDecEqLe Low Mid TLLowMid = No (\eq -> case eq of {})
tierDecEqLe Low High TLLowHigh = No (\eq -> case eq of {})
tierDecEqLe Mid Mid TLMidMid = Yes Refl
tierDecEqLe Mid High TLMidHigh = No (\eq -> case eq of {})
tierDecEqLe High High TLHighHigh = Yes Refl

tierSlackStrict ::
    foreach (x :: Tier) ->
    foreach (y :: Tier) ->
    TierLE x y ->
    Not (x :~: y) ->
    NatOrd.LTNat (slackTier y) (slackTier x)
tierSlackStrict Low Low TLLowLow neq = absurd (neq Refl)
tierSlackStrict Low Mid TLLowMid _ = LESucc (LESucc LEZero)
tierSlackStrict Low High TLLowHigh _ = LESucc LEZero
tierSlackStrict Mid Mid TLMidMid neq = absurd (neq Refl)
tierSlackStrict Mid High TLMidHigh _ = LESucc LEZero
tierSlackStrict High High TLHighHigh neq = absurd (neq Refl)

tierBotFromPre :: forall {q :: Tier}. TierLE (stepTier q) q -> TierLE Low q
tierBotFromPre TLHighHigh = TLLowHigh

data BoolLE (x :: Bool) (y :: Bool) where
    BLFF :: BoolLE False False
    BLFT :: BoolLE False True
    BLTT :: BoolLE True True

boolLERefl :: foreach (b :: Bool) -> BoolLE b b
boolLERefl False = BLFF
boolLERefl True = BLTT

boolLETrans :: forall {x :: Bool} {y :: Bool} {z :: Bool}. BoolLE x y -> BoolLE y z -> BoolLE x z
boolLETrans BLFF yz = yz
boolLETrans BLFT BLTT = BLFT
boolLETrans BLTT BLTT = BLTT

boolDecEqLe :: foreach (x :: Bool) -> foreach (y :: Bool) -> BoolLE x y -> Dec (x :~: y)
boolDecEqLe False False BLFF = Yes Refl
boolDecEqLe False True BLFT = No (\eq -> case eq of {})
boolDecEqLe True True BLTT = Yes Refl

boolSlackUpLe :: foreach (x :: Bool) -> foreach (y :: Bool) -> BoolLE x y -> LE (boolSlackUp y) (boolSlackUp x)
boolSlackUpLe False False BLFF = LESucc LEZero
boolSlackUpLe False True BLFT = LEZero
boolSlackUpLe True True BLTT = LEZero

boolSlackUpLt ::
    foreach (x :: Bool) ->
    foreach (y :: Bool) ->
    BoolLE x y ->
    Not (x :~: y) ->
    NatOrd.LTNat (boolSlackUp y) (boolSlackUp x)
boolSlackUpLt False False BLFF neq = absurd (neq Refl)
boolSlackUpLt False True BLFT _ = LESucc LEZero
boolSlackUpLt True True BLTT neq = absurd (neq Refl)

flagsUpInfl :: foreach (xs :: [Bool]) -> Lfp.ListLE BoolLE xs (stepFlagsUp xs)
flagsUpInfl [] = Lfp.ListLENil
flagsUpInfl (False : []) = Lfp.ListLECons BLFT Lfp.ListLENil
flagsUpInfl (True : []) = Lfp.ListLECons BLTT Lfp.ListLENil
flagsUpInfl (False : False : rest) = Lfp.ListLECons BLFT (Lfp.ListLECons BLFF (Lfp.listLERefl boolLERefl rest))
flagsUpInfl (False : True : rest) = Lfp.ListLECons BLFT (Lfp.ListLECons BLTT (Lfp.listLERefl boolLERefl rest))
flagsUpInfl (True : False : rest) = Lfp.ListLECons BLTT (Lfp.ListLECons BLFT (Lfp.listLERefl boolLERefl rest))
flagsUpInfl (True : True : rest) = Lfp.ListLECons BLTT (Lfp.ListLECons BLTT (Lfp.listLERefl boolLERefl rest))

flagsUpMono ::
    forall {xs :: [Bool]} {ys :: [Bool]}.
    Lfp.ListLE BoolLE xs ys ->
    Lfp.ListLE BoolLE (stepFlagsUp xs) (stepFlagsUp ys)
flagsUpMono Lfp.ListLENil = Lfp.ListLENil
flagsUpMono (Lfp.ListLECons _ Lfp.ListLENil) = Lfp.ListLECons BLTT Lfp.ListLENil
flagsUpMono (Lfp.ListLECons xLe (Lfp.ListLECons yLe restLe)) =
    Lfp.ListLECons BLTT (Lfp.ListLECons (orMono xLe yLe) restLe)
  where
    orMono :: forall {a :: Bool} {b :: Bool} {c :: Bool} {d :: Bool}. BoolLE a b -> BoolLE c d -> BoolLE (a || c) (b || d)
    orMono BLFF BLFF = BLFF
    orMono BLFF BLFT = BLFT
    orMono BLFF BLTT = BLTT
    orMono BLFT BLFF = BLFT
    orMono BLFT BLFT = BLFT
    orMono BLFT BLTT = BLTT
    orMono BLTT _ = BLTT

boolBotFromLe :: forall {x :: Bool} {y :: Bool}. BoolLE x y -> BoolLE False y
boolBotFromLe BLFF = BLFF
boolBotFromLe BLFT = BLFT
boolBotFromLe BLTT = BLFT

checkFixedPoint :: Bool
checkFixedPoint =
    let tierSys :: Lfp.FiniteHeightSystem Tier TierLE stepTier slackTier
        tierSys =
            Lfp.MkFiniteHeightSystem
                tierRefl
                tierTrans
                (\x -> Reveal (stepTier x) Refl)
                (\x -> Reveal (slackTier x) Refl)
                tierInfl
                tierMono
                tierDecEqLe
                tierSlackStrict
        tierOk = case Lfp.lfpLoop tierSys (Succ (Succ Zero)) Low (LESucc (LESucc LEZero)) tierBotFromPre of
            Pair fp _ -> fp == High
        upSys :: Lfp.FiniteHeightSystem [Bool] (Lfp.ListLE BoolLE) stepFlagsUp (Lfp.listSlack boolSlackUp)
        upSys =
            Lfp.MkFiniteHeightSystem
                (Lfp.listLERefl boolLERefl)
                (Lfp.listLETrans boolLETrans)
                (\xs -> Reveal (stepFlagsUp xs) Refl)
                (\xs -> Reveal (Lfp.listSlack boolSlackUp xs) Refl)
                flagsUpInfl
                flagsUpMono
                (Lfp.listDecEqLe boolDecEqLe)
                (Lfp.listSlackStrict boolSlackUp (\b -> Reveal (boolSlackUp b) Refl) boolDecEqLe boolSlackUpLe boolSlackUpLt)
        upOk =
            case Lfp.lfpLoop
                upSys
                (Succ (Succ Zero))
                [False, False]
                (LESucc (LESucc LEZero))
                ( \qPre -> case qPre of
                    Lfp.ListLECons b0 (Lfp.ListLECons b1 Lfp.ListLENil) ->
                        Lfp.ListLECons (boolBotFromLe b0) (Lfp.ListLECons (boolBotFromLe b1) Lfp.ListLENil)
                    _ -> error "shape"
                ) of
                Pair fp _ -> fp == [True, True]
        boolUpSys :: Lfp.FiniteHeightSystem Bool BoolLeTop (\_ -> True) boolSlackUp
        boolUpSys =
            Lfp.MkFiniteHeightSystem
                (\case False -> BTF; True -> BTT)
                (\a b -> case (a, b) of (BTF, _) -> BTF; (BTT, BTT) -> BTT)
                (\_ -> Reveal True Refl)
                (\b -> Reveal (boolSlackUp b) Refl)
                (\case False -> BTF; True -> BTT)
                (\_ -> BTT)
                ( \x y xy -> case x of
                    False -> case y of
                        False -> Yes Refl
                        True -> No (\case {})
                    True -> case y of
                        False -> case xy of {}
                        True -> Yes Refl
                )
                ( \x y xy neq -> case x of
                    False -> case y of
                        False -> absurd (neq Refl)
                        True -> LESucc LEZero
                    True -> case y of
                        False -> case xy of {}
                        True -> absurd (neq Refl)
                )
        lfpOk = case Lfp.leastPrefixedPoint boolUpSys False BTF of
            Pair fp _ -> fp
        boolDownSys :: Lfp.DualFiniteHeightSystem Bool BoolLeBot (\_ -> False) boolSlackDown
        boolDownSys =
            Lfp.MkDualFiniteHeightSystem
                (\case False -> BBF; True -> BBT)
                (\a b -> case (a, b) of (_, BBT) -> BBT; (BBF, BBF) -> BBF)
                (\_ -> Reveal False Refl)
                (\b -> Reveal (boolSlackDown b) Refl)
                (\case False -> BBF; True -> BBT)
                (\_ -> BBF)
                ( \x y yx -> case x of
                    False -> case y of
                        False -> Yes Refl
                        True -> case yx of {}
                    True -> case y of
                        False -> No (\case {})
                        True -> Yes Refl
                )
                ( \x y yx neq -> case x of
                    False -> case y of
                        False -> absurd (neq Refl)
                        True -> case yx of {}
                    True -> case y of
                        False -> LESucc LEZero
                        True -> absurd (neq Refl)
                )
        gfpOk = case Lfp.greatestPostfixedPoint boolDownSys True BBT of
            Pair fp _ -> not fp
        -- Invariant-guarded LFP over fixed-length 2-element Bool lists (only states of length 2 satisfy inv)
        invSys :: Lfp.InvFiniteHeightSystem [Bool] (\xs -> Thin.Len xs (Succ (Succ Zero))) (\q -> Lfp.ListLE BoolLE (stepFlagsUp q) q) (Lfp.ListLE BoolLE) stepFlagsUp (Lfp.listSlack boolSlackUp)
        invSys =
            Lfp.MkInvFiniteHeightSystem
                (\xs -> Reveal (stepFlagsUp xs) Refl)
                (\xs -> Reveal (Lfp.listSlack boolSlackUp xs) Refl)
                ( \_ len2 -> case len2 of
                    Thin.LenCons (Thin.LenCons Thin.LenNil) -> Thin.LenCons (Thin.LenCons Thin.LenNil)
                )
                (\xs _ -> flagsUpInfl xs)
                (\_ _ qPre xLeQ -> Lfp.listLETrans boolLETrans (flagsUpMono xLeQ) qPre)
                (\x y _ _ -> Lfp.listDecEqLe boolDecEqLe x y)
                (\x y _ _ -> Lfp.listSlackStrict boolSlackUp (\b -> Reveal (boolSlackUp b) Refl) boolDecEqLe boolSlackUpLe boolSlackUpLt x y)
        invLfpOk =
            case Lfp.invLeastPrefixedPoint
                invSys
                [False, False]
                (Thin.LenCons (Thin.LenCons Thin.LenNil))
                ( \qPre -> case qPre of
                    Lfp.ListLECons b0 (Lfp.ListLECons b1 Lfp.ListLENil) ->
                        Lfp.ListLECons (boolBotFromLe b0) (Lfp.ListLECons (boolBotFromLe b1) Lfp.ListLENil)
                    _ -> error "shape"
                ) of
                Pair fp (Lfp.MkIsInvLeastPrefixedPoint _ Refl _) -> fp == [True, True]
        invDualSys :: Lfp.InvDualFiniteHeightSystem Bool (\_ -> ()) (\q -> BoolLeBot q False) BoolLeBot (\_ -> False) boolSlackDown
        invDualSys =
            Lfp.MkInvDualFiniteHeightSystem
                (\_ -> Reveal False Refl)
                (\b -> Reveal (boolSlackDown b) Refl)
                (\_ () -> ())
                (\case False -> \_ -> BBF; True -> \_ -> BBT)
                (\_ () qSound _ -> qSound)
                ( \x y () () yx -> case x of
                    False -> case y of
                        False -> Yes Refl
                        True -> case yx of {}
                    True -> case y of
                        False -> No (\case {})
                        True -> Yes Refl
                )
                ( \x y () () yx neq -> case x of
                    False -> case y of
                        False -> absurd (neq Refl)
                        True -> case yx of {}
                    True -> case y of
                        False -> LESucc LEZero
                        True -> absurd (neq Refl)
                )
        invGfpOk =
            case Lfp.invGreatestPostfixedPoint invDualSys True () (\_ -> BBT) of
                Pair fp (Lfp.MkIsInvGreatestPostfixedPoint () Refl _) -> not fp
     in tierOk && upOk && lfpOk && gfpOk && invLfpOk && invGfpOk

data BoolLeTop (x :: Bool) (y :: Bool) where
    BTF :: BoolLeTop False y
    BTT :: BoolLeTop True True

data BoolLeBot (x :: Bool) (y :: Bool) where
    BBF :: BoolLeBot False False
    BBT :: BoolLeBot x True

data DecStep (m :: Nat) (n :: Nat) where
    DecByOne :: forall {n :: Nat}. DecStep (Succ n) n

data ParDec (m :: Nat) (n :: Nat) where
    ParStay :: forall {n :: Nat}. ParDec n n
    ParToZero :: forall {n :: Nat}. ParDec n Zero

parTriangle :: Rw.Triangle ParDec (\_ -> Zero)
parTriangle ParStay = ParToZero
parTriangle ParToZero = ParStay

decDet :: Rw.Deterministic DecStep
decDet DecByOne DecByOne = Refl

zeroNF :: Rw.NormalForm DecStep Zero
zeroNF = \case {}

data ParRefl (m :: Nat) (n :: Nat) where
    PRRefl :: forall {n :: Nat}. ParRefl n n
    PRStep :: forall {n :: Nat}. ParRefl (Succ n) n

parReflDiamond :: Rw.Diamond ParRefl
parReflDiamond PRRefl xz = Rw.MkJoin1 xz PRRefl
parReflDiamond xy PRRefl = Rw.MkJoin1 PRRefl xy
parReflDiamond PRStep PRStep = Rw.MkJoin1 PRRefl PRRefl

parTriangleR :: Rw.TriangleR ParDec (\_ -> Zero)
parTriangleR _ ParStay = ParToZero
parTriangleR _ ParToZero = ParStay

parTarget :: Rw.StepTarget ParDec
parTarget x ParStay = Reveal x Refl
parTarget _ ParToZero = Reveal Zero Refl

parReflTarget :: Rw.StepTarget ParRefl
parReflTarget x step = case step of
    PRRefl -> Reveal x Refl
    PRStep -> case x of
        Succ n -> Reveal n Refl

parReflSource :: Rw.StepSource ParRefl
parReflSource x step = case step of
    PRRefl -> Reveal x Refl
    PRStep -> Reveal (Succ x) Refl

parReflDiamondR :: Rw.DiamondR ParRefl
parReflDiamondR _ = parReflDiamond

data PairStep (p :: (Nat, Nat)) (q :: (Nat, Nat)) where
    PairStepL :: DecStep a a' -> PairStep '(a, b) '(a', b)
    PairStepR :: DecStep b b' -> PairStep '(a, b) '(a, b')

data ListStep (xs :: [Nat]) (ys :: [Nat]) where
    ListStepH :: DecStep x y -> ListStep (x : xs) (y : xs)
    ListStepT :: ListStep xs ys -> ListStep (x : xs) (x : ys)

checkRewriting :: Bool
checkRewriting =
    let twoToZero :: Rw.Star DecStep (Succ (Succ Zero)) Zero
        twoToZero = Rw.StarStep DecByOne (Rw.starSingle DecByOne)
        detOk = case Rw.detStarToNF decDet twoToZero twoToZero zeroNF zeroNF of
            Refl -> True
        confPar :: Rw.Confluent ParDec
        confPar = Rw.triangleToConfluent @(\_ -> Zero) parTriangle
        confDec :: Rw.Confluent DecStep
        confDec =
            Rw.sandwichedConfluent
                (\DecByOne -> PRStep)
                (\case PRRefl -> Rw.StarRefl; PRStep -> Rw.starSingle DecByOne)
                (Rw.diamondToConfluent parReflDiamond)
        convZero :: Rw.Conv DecStep Zero Zero
        convZero = Rw.convTrans (Rw.convSym (Rw.starToConv twoToZero)) (Rw.starToConv twoToZero)
        nfUniqueOk =
            case Rw.confluentUniqueNF confDec convZero zeroNF zeroNF of
                Refl -> True
        parConv :: Rw.Conv ParDec (Succ (Succ Zero)) (Succ Zero)
        parConv = Rw.ConvFwd ParToZero (Rw.ConvBwd ParToZero Rw.ConvRefl)
        crOk = case Rw.confluentToChurchRosser confPar parConv of
            Rw.MkJoin _ _ -> True
        jtOk = case Rw.joinTrans confPar (Rw.MkJoin (Rw.starSingle ParToZero) Rw.StarRefl) (Rw.MkJoin Rw.StarRefl (Rw.starSingle ParToZero)) of
            Rw.MkJoin _ _ -> True
        simOk = case Rw.simWeakToStar @(\_ -> Zero) (\DecByOne -> Rw.OptZero :: Rw.OptStep DecStep Zero Zero) twoToZero of
            Rw.StarRefl -> True
            Rw.StarStep _ _ -> False
        confParR :: Rw.ConfluentR ParDec
        confParR = Rw.triangleToConfluentR @(\_ -> Zero) parTarget parTriangleR
        confParReflR :: Rw.ConfluentR ParRefl
        confParReflR = Rw.diamondToConfluentR parReflTarget parReflDiamondR
        confDecR :: Rw.ConfluentR DecStep
        confDecR =
            Rw.sandwichedConfluentR
                (\DecByOne -> PRStep)
                (\case PRRefl -> Rw.StarRefl; PRStep -> Rw.starSingle DecByOne)
                confParReflR
        retOk =
            (case confParR (Succ (Succ Zero)) (Rw.starSingle ParToZero) (Rw.starSingle ParStay) of Rw.MkJoin _ _ -> True)
                && (case Rw.joinTransR confParR Zero (Rw.MkJoin (Rw.starSingle ParToZero) Rw.StarRefl) (Rw.MkJoin Rw.StarRefl (Rw.starSingle ParToZero)) of Rw.MkJoin _ _ -> True)
                && (case confDecR (Succ (Succ Zero)) twoToZero (Rw.starSingle DecByOne) of Rw.MkJoin _ _ -> True)
                && ( case Rw.confluentToChurchRosserR parReflTarget parReflSource confParReflR (Succ Zero) (Rw.ConvFwd PRStep (Rw.ConvBwd PRStep Rw.ConvRefl)) of
                        Rw.MkJoin _ _ -> True
                   )
        parStar :: Rw.Star ParRefl (Succ Zero) Zero
        parStar = Rw.starSingle PRStep
        parJoin :: Rw.Join ParRefl (Succ Zero) Zero
        parJoin = Rw.MkJoin parStar Rw.StarRefl
        decJoin :: Rw.Join DecStep (Succ (Succ Zero)) Zero
        decJoin = Rw.MkJoin twoToZero Rw.StarRefl
        congOk =
            (case Rw.starMapR parReflTarget (\_ s -> s) (Succ Zero) parStar of Rw.StarStep _ _ -> True)
                && (case Rw.joinMap (\DecByOne -> PRStep) decJoin of Rw.MkJoin _ _ -> True)
                && (case Rw.joinMapR parReflTarget (\_ s -> s) (Succ Zero) Zero parJoin of Rw.MkJoin _ _ -> True)
                && (case Rw.joinImage @Succ (\DecByOne -> DecByOne) decJoin of Rw.MkJoin _ _ -> True)
                && (case Rw.starMap2 @'(,) PairStepL PairStepR twoToZero (Rw.starSingle DecByOne) of Rw.StarStep _ _ -> True)
                && (case Rw.joinMap2 @'(,) PairStepL PairStepR decJoin decJoin of Rw.MkJoin _ _ -> True)
                && (case Rw.starAll2 PRRefl (All.ACons2 parStar (All.ACons2 Rw.StarRefl All.ANil2)) of Rw.StarStep _ _ -> True)
                && (case Rw.joinAll2 PRRefl (All.ACons2 parJoin (All.ACons2 Rw.joinRefl All.ANil2)) of Rw.MkJoin _ _ -> True)
                && (case Rw.starAll2With ListStepH ListStepT (All.ACons2 twoToZero (All.ACons2 Rw.StarRefl All.ANil2)) of Rw.StarStep _ _ -> True)
                && (case Rw.joinAll2With ListStepH ListStepT (All.ACons2 decJoin (All.ACons2 Rw.joinRefl All.ANil2)) of Rw.MkJoin _ _ -> True)
     in detOk && crOk && jtOk && simOk && nfUniqueOk && retOk && congOk && case confDec twoToZero (Rw.starSingle DecByOne) of Rw.MkJoin _ _ -> True

checkThinning :: Bool
checkThinning =
    let zero = Zero
        one = Succ zero
        two = Succ one
        three = Succ two
        xs :: [Nat]
        xs = [zero, two]
        ins :: Thin.Insert '[Zero, Succ (Succ Zero)] (Succ Zero) (Succ Zero) '[Zero, Succ Zero, Succ (Succ Zero)]
        ins = Thin.InsertThere Thin.InsertHere
        lk0 :: Thin.Lookup '[Zero, Succ (Succ Zero)] Zero Zero
        lk0 = Thin.LookupHere
        lk1 :: Thin.Lookup '[Zero, Succ (Succ Zero)] (Succ Zero) (Succ (Succ Zero))
        lk1 = Thin.LookupThere Thin.LookupHere
        lkIns :: Thin.Lookup '[Zero, Succ Zero, Succ (Succ Zero)] (Succ Zero) (Succ Zero)
        lkIns = Thin.insertLookupHere ins
        lkShifted :: Thin.Lookup '[Zero, Succ Zero, Succ (Succ Zero)] (Succ (Succ Zero)) (Succ (Succ Zero))
        lkShifted = Thin.insertLookupShift ins lk1
        lkThicked :: Thin.Lookup '[Zero, Succ (Succ Zero)] (Succ Zero) (Succ (Succ Zero))
        lkThicked = Thin.insertLookupThick one two one ins lkShifted Refl
        decOk =
            (case Thin.lookupDec xs one of Yes (Thin.MkLookupAt _) -> True; No _ -> False)
                && (case Thin.lookupDec xs three of No _ -> True; Yes _ -> False)
        lenOk =
            case Thin.lenUnique (Thin.lengthToLen xs) (Thin.LenCons (Thin.LenCons Thin.LenNil)) of
                Refl ->
                    case Thin.lenEqLength (Thin.insertLen ins (Thin.lengthToLen xs)) of
                        Refl -> case Thin.lookupLtLen lkIns (Thin.insertLen ins (Thin.lengthToLen xs)) of
                            LESucc _ -> True
        uniqOk =
            (case Thin.lookupUnique lk0 Thin.LookupHere of Refl -> True)
                && (case Thin.lookupUnique lkThicked lk1 of Refl -> True)
        shiftOk =
            (case Thin.shiftVarLt two one (LESucc (LESucc LEZero)) of Refl -> True)
                && (case Thin.shiftVarLtE (LESucc (LESucc LEZero) :: NatOrd.LTNat (Succ Zero) (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.shiftVarGe one two (LESucc LEZero) of Refl -> True)
                && (case Thin.shiftVarGeE (LESucc LEZero :: LE (Succ Zero) (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.shiftVarShiftVar one two three (LESucc LEZero) of Refl -> True)
                && (case Thin.shiftVarShiftVarE (LESucc LEZero :: LE (Succ Zero) (Succ (Succ Zero))) three of Refl -> True)
                && (case Thin.shiftVarMonoLeE two (LESucc LEZero :: LE (Succ Zero) (Succ (Succ Zero))) of LESucc _ -> True)
                && (case Thin.shiftVarMonoLtE two (LESucc (LESucc LEZero) :: NatOrd.LTNat (Succ Zero) (Succ (Succ Zero))) of LESucc _ -> True)
                && (case Thin.thickEq two of Refl -> True)
                && (case Thin.thickLtE (LESucc (LESucc LEZero) :: NatOrd.LTNat (Succ Zero) (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.thickGtE (LESucc LEZero :: LE (Succ Zero) (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.thickShiftVar one two of Refl -> True)
                && (case Thin.shiftVarThick one three two Refl of Refl -> True)
        f0 :: Fin (Succ (Succ (Succ Zero)))
        f0 = FZ
        f1 :: Fin (Succ (Succ (Succ Zero)))
        f1 = FS FZ
        f2 :: Fin (Succ (Succ (Succ Zero)))
        f2 = FS (FS FZ)
        finOk =
            (case Thin.finToNatShift f1 (FZ :: Fin (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.finToNatShift f1 (FS FZ :: Fin (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.thickFinEq f1 of Refl -> True)
                && (case Thin.thickFinShift f1 (FZ :: Fin (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.thickFinShift f1 (FS FZ :: Fin (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.shiftFinThick (FS FZ :: Fin (Succ (Succ (Succ Zero)))) (FS (FS FZ)) (FS FZ :: Fin (Succ (Succ Zero))) Refl of Refl -> True)
                && (case Thin.thickFinView f1 f1 of Thin.ThickEq -> True; _ -> False)
                && (case Thin.thickFinView f1 f2 of Thin.ThickNeq j Refl -> j == (FS FZ :: Fin (Succ (Succ Zero))); _ -> False)
                && (case Thin.thickFinView f1 f0 of Thin.ThickNeq j Refl -> j == (FZ :: Fin (Succ (Succ Zero))); _ -> False)
                && Thin.thickFin f1 f1 == Nothing
                && Thin.thickFin f1 f2 == Just (FS FZ :: Fin (Succ (Succ Zero)))
                && Thin.thickFin f1 f0 == Just (FZ :: Fin (Succ (Succ Zero)))
        th1 :: Thin.Thin (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))
        th1 = Thin.TDrop (Thin.TKeep (Thin.TKeep Thin.TNil))
        th2 :: Thin.Thin (Succ Zero) (Succ (Succ Zero))
        th2 = Thin.TKeep (Thin.TDrop Thin.TNil)
        th3 :: Thin.Thin (Succ Zero) (Succ Zero)
        th3 = Thin.idThin one
        thinOk =
            (case Thin.idThinL th1 of Refl -> True)
                && (case Thin.idThinR th1 of Refl -> True)
                && (case Thin.compThinAssoc th1 th2 th3 of Refl -> True)
                && (case Thin.thinFinId (FZ :: Fin (Succ Zero)) of Refl -> True)
                && (case Thin.thinFinComp th1 th2 (FZ :: Fin (Succ Zero)) of Refl -> True)
                && (case Thin.thinFinCoface f1 (FS FZ :: Fin (Succ (Succ Zero))) of Refl -> True)
                && (case Thin.thinFin (Thin.cofaceThin two f1) (FS FZ :: Fin (Succ (Succ Zero))) of FS (FS FZ) -> True; _ -> False)
     in decOk && lenOk && uniqOk && shiftOk && finOk && thinOk

checkLatticeOrder :: Bool
checkLatticeOrder =
    let boolOk =
            (case LatOrd.joinLERefl LatOrd.boolIsJoinSemilattice True of LatOrd.MkJoinLE Refl -> True)
                && (case LatOrd.botIsLeast LatOrd.boolIsBoundedJoinSemilattice True of LatOrd.MkJoinLE Refl -> True)
                && (case LatOrd.topIsGreatest LatOrd.boolIsBoundedLattice False True Refl of LatOrd.MkJoinLE Refl -> True)
                && ( case LatOrd.joinLEToMeetLE LatOrd.boolIsLattice False True (LatOrd.MkJoinLE Refl) of
                        LatOrd.MkMeetLE Refl ->
                            case LatOrd.meetLEToJoinLE LatOrd.boolIsLattice False True (LatOrd.MkMeetLE Refl) of
                                LatOrd.MkJoinLE Refl -> True
                   )
                && ( case LatOrd.joinLEAntisym LatOrd.boolIsJoinSemilattice True True (LatOrd.MkJoinLE Refl) (LatOrd.MkJoinLE Refl) of
                        Refl -> True
                   )
                && ( case LatOrd.joinMono
                        LatOrd.boolIsJoinSemilattice
                        False
                        True
                        False
                        False
                        (\u v -> Reveal (u || v) Refl)
                        (LatOrd.MkJoinLE Refl)
                        (LatOrd.MkJoinLE Refl) of
                        LatOrd.MkJoinLE Refl -> True
                   )
                && ( case LatOrd.boundedJoinIsCommMonoid LatOrd.boolIsBoundedJoinSemilattice of
                        Alg.MkIsCommutativeMonoid (Alg.MkIsMonoid _ idL idR) _ ->
                            case Alg.monoidUnitUnique @(||) False False idL idR of
                                Refl -> True
                   )
        n1, n2, n3 :: Nat
        n1 = Succ Zero
        n2 = Succ (Succ Zero)
        n3 = Succ (Succ (Succ Zero))
        natOk =
            ( case LatOrd.joinLETrans
                (LatOrd.bJoinSemilattice LatOrd.natMaxIsBoundedJoinSemilattice)
                n1
                n2
                n3
                (LatOrd.natLEToMaxJoinLE n1 n2 (LESucc LEZero))
                (LatOrd.natLEToMaxJoinLE n2 n3 (LESucc (LESucc LEZero))) of
                le13@(LatOrd.MkJoinLE Refl) ->
                    case LatOrd.natMaxJoinLEToLE n1 n3 le13 of
                        LESucc LEZero -> True
                        _ -> False
            )
                && ( case LatOrd.joinLEToMeetLE LatOrd.natIsLattice n1 n3 (LatOrd.MkJoinLE Refl) of
                        LatOrd.MkMeetLE Refl ->
                            case LatOrd.meetLEToJoinLE LatOrd.natIsLattice n1 n3 (LatOrd.MkMeetLE Refl) of
                                LatOrd.MkJoinLE Refl -> True
                   )
                && ( case LatOrd.joinMono
                        (LatOrd.bJoinSemilattice LatOrd.natMaxIsBoundedJoinSemilattice)
                        n1
                        n2
                        n2
                        n3
                        (\u v -> Reveal (maxNat u v) Refl)
                        (LatOrd.MkJoinLE Refl)
                        (LatOrd.MkJoinLE Refl) of
                        LatOrd.MkJoinLE Refl -> True
                   )
                && ( case LatOrd.orderedMonoidMono2
                        LatOrd.natPlusIsOrderedMonoid
                        n1
                        n2
                        n2
                        n3
                        (LESucc LEZero)
                        (LESucc (LESucc LEZero)) of
                        LESucc (LESucc (LESucc LEZero)) -> True
                        _ -> False
                   )
     in boolOk && natOk

checkWellFounded :: Bool
checkWellFounded =
    let one :: Nat
        one = Succ Zero
        three :: Nat
        three = Succ (Succ one)
        xs0 :: [Nat]
        xs0 = [Zero, one, three]
        -- Prove LE Zero n for all n via strong induction on Nat (halving/decrementing)
        zeroLeAll :: foreach (n :: Nat) -> LE Zero n
        zeroLeAll =
            Wf.strongIndNat @(\n -> LE Zero n)
                ( \n ih -> case n of
                    Zero -> LEZero
                    Succ Zero -> LEZero
                    Succ (Succ k) -> case ih k (LESucc (NatOrd.ltToLe (NatOrd.leToLtSucc (NatOrd.leRefl k)))) of
                        LEZero -> LEZero
                )
        -- Prove every list has LE Zero (size xs) via measureInd on size
        listMeasureProof :: foreach (xs :: [Nat]) -> LE Zero (size xs)
        listMeasureProof =
            Wf.measureInd @size @(\xs -> LE Zero (size xs))
                (\xs -> Reveal (size xs) Refl)
                ( \xs ih -> case xs of
                    [] -> LEZero
                    _ : rest -> case ih rest (NatOrd.leToLtSucc (NatOrd.leRefl (size rest))) of
                        LEZero -> LEZero
                )
        accStepOk = case Wf.accStep (Wf.wfNat three) (LESucc (LESucc (LESucc LEZero))) of
            Wf.Acc _ -> True
        invOk = case Wf.measureWf @size (\xs -> Reveal (size xs) Refl) [Zero, three] of
            Wf.Acc _ -> True
     in (case zeroLeAll three of LEZero -> True)
            && (case listMeasureProof xs0 of LEZero -> True)
            && accStepOk
            && invOk

checkEnv :: Bool
checkEnv =
    let n1 = Succ Zero
        n2 = Succ n1
        v3 :: Vec Nat (Succ (Succ (Succ Zero)))
        v3 = VCons Zero (VCons n1 (VCons n2 VNil))
        th1 :: Thin.Thin (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))
        th1 = Thin.TDrop (Thin.TKeep (Thin.TKeep Thin.TNil))
        th2 :: Thin.Thin (Succ Zero) (Succ (Succ Zero))
        th2 = Thin.TKeep (Thin.TDrop Thin.TNil)
        th3 :: Thin.Thin (Succ Zero) (Succ Zero)
        th3 = Thin.idThin n1
        s1 :: Env.Sub Fin (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))
        s1 = Env.renToSub th1
        s2 :: Env.Sub Fin (Succ Zero) (Succ (Succ Zero))
        s2 = Env.renToSub th2
        s3 :: Env.Sub Fin (Succ Zero) (Succ Zero)
        s3 = Env.idFinSub n1
        f3 :: Fin (Succ (Succ (Succ Zero)))
        f3 = FS FZ
        vecOk =
            (case Env.selectVecId v3 of Refl -> True)
                && (case Env.selectVecComp th1 th2 v3 of Refl -> True)
                && (case Env.lookupSelectVec th1 (FS FZ) v3 of Refl -> True)
                && (case Env.selectVecMap (\x -> Succ x) th1 v3 of Refl -> True)
                && Env.selectVec th1 v3 == VCons n1 (VCons n2 VNil)
        subOk =
            (case Env.selectSubId s1 of Refl -> True)
                && (case Env.selectSubComp th2 th3 s1 of Refl -> True)
                && (case Env.lookupSelectSub th2 FZ s1 of Refl -> True)
                && (case Env.lookupMapSub (\x -> FS x) FZ s1 of Refl -> True)
                && (case Env.mapSubSelect (\x -> FS x) th2 s1 of Refl -> True)
                && (case Env.lookupRenToSub th1 (FS FZ) of Refl -> True)
                && (case Env.lookupIdFinSub (Succ (Succ (Succ Zero))) f3 of Refl -> True)
                && (case Env.lookupCompFinSub s1 s2 FZ of Refl -> True)
                && (case Env.idFinSubL (Succ (Succ (Succ Zero))) s1 of Refl -> True)
                && (case Env.idFinSubR (Succ (Succ Zero)) s1 of Refl -> True)
                && (case Env.compFinSubAssoc s1 s2 s3 of Refl -> True)
                && (case Env.renToSubComp th1 th2 of Refl -> True)
                && Env.lookupSub FZ (Env.singleFinSub n2 (FS FZ :: Fin (Succ (Succ Zero)))) == FS FZ
                && Env.lookupSub (FS FZ) (Env.liftFinSub s2) == FS FZ
                && Env.lookupSub FZ (Env.tabulateSub n2 (\i -> i)) == FZ
                && Env.lookupSub FZ (Env.compSub (\s i -> Env.lookupSub i s) s1 s2) == FS FZ
     in vecOk && subOk

main :: IO ()
main =
    if checkIso && checkRelation && checkAlgebra && checkCategory && checkCategoryTheory && checkToposTheory && checkNatOrder && checkFixedPoint && checkRewriting && checkThinning && checkLatticeOrder && checkWellFounded && checkEnv
        then pure ()
        else fail "dependent-math test suite failed"
