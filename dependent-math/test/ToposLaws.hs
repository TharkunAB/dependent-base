{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

module ToposLaws (checkToposTheory) where

import Data.Category.Dependent (CompMor, PreorderMor (..), ThinEq (..))
import Data.Category.Functor.Dependent (
    Dict (..),
    EqMor (..),
    FullAndFaithful (..),
    FullPreimage (..),
    GenCat (..),
    GenCatIso (..),
    IsFaithful (..),
    IsFull (..),
    IsGenCatIso (..),
    (~==),
 )
import Data.Category.Limits.Dependent (
    BinProduct (..),
    BinProductAt (..),
    EqualizerAt (..),
    ProductMediator (..),
    Pullback (..),
    PullbackAt (..),
    PullbackMediator (..),
    setoidEqualizer,
    setoidProduct,
    setoidPullback,
    setoidTerminal,
 )
import Data.Category.Sheaf.Dependent (
    AlexandrovTop,
    Amalgamation (..),
    CovFamMem,
    DenseCovering (..),
    DenseWitness (..),
    EmptySieve,
    FactorsThrough (..),
    GrothendieckPretopology (..),
    GrothendieckTopology (..),
    InGenSieve (..),
    IsCovFam,
    IsSeparated (..),
    IsSheaf (..),
    MaximalSieve,
    PretopCovering (..),
    PretopTag,
    Sh (..),
    Sieve (..),
    SieveEq (..),
    SieveSub (..),
    Site (..),
    TrivialTop,
    alexandrovSite,
    alexandrovTopology,
    coveringMono,
    denseSite,
    denseTopology,
    emptySieve,
    emptySieveSub,
    everyPresheafIsAlexandrovSheaf,
    everyPresheafIsTrivialSheaf,
    maximalSieve,
    pretopologyToTopology,
    principalSieve,
    principalSieveMemSelf,
    pullbackSieve,
    pullbackSieveComp,
    pullbackSieveId,
    sectionMatchingFamily,
    sheafInclFullAndFaithful,
    sheafIsSeparated,
    sheafIsoPreserved,
    sieveEqRefl,
    sieveEqSym,
    sieveEqTrans,
    sieveSubMaximal,
    trivialSite,
    trivialTopology,
 )
import Data.Category.Topos.Dependent (
    BoolForm (..),
    BoolHeyting,
    BoolLE (..),
    CCC (..),
    ClassifyResult (..),
    ExpElem (..),
    ExpMediator (..),
    Exponential (..),
    HEquiv (..),
    InImage (..),
    IsMono (..),
    PropCharSquare (..),
    PropElem (..),
    PropEntails (..),
    PropHeyting,
    PropHolds (..),
    PropIff (..),
    PropSetoid,
    SomeBinProduct (..),
    SomeExponential (..),
    SomePullback (..),
    SplitMono (..),
    ToposBinaryOp (..),
    ToposEqResult (..),
    ToposPowerResult (..),
    UnitCatEq (..),
    bDecide,
    boolDoubleNegElim,
    boolExcludedMiddle,
    boolHeytingAlgebra,
    compIsMono,
    diagIsMono,
    equalizerIsMono,
    exponentialUnique,
    finiteLimitsGivePullbacks,
    heytingContrapositive,
    heytingDeMorganAndWeak,
    heytingDeMorganOr,
    heytingDoubleNegIntro,
    heytingMeetDistributesOverJoin,
    heytingModusPonens,
    heytingNonContradiction,
    heytingTripleNeg,
    idIsMono,
    isoIsMono,
    propCharMor,
    propHeytingAlgebra,
    pullbackPreservesMono,
    setoidCCC,
    setoidExponential,
    setoidHasFiniteLimits,
    splitMonoClassify,
    splitMonoIsMono,
    subobjectClassifierUnique,
    terminalDomainIsMono,
    toposAnd,
    toposEquality,
    toposImp,
    toposPowerObj,
    unitElementaryTopos,
    unitSubobjectClassifier,
    withPropTrue,
 )
import Data.Category.Yoneda.Dependent (
    ApplySH,
    ApplySetoidTag,
    DiscreteSetoid,
    EqS (..),
    FstP,
    IsSetoid (..),
    PSh (..),
    ProdSetoid,
    ProdSetoidEq (..),
    SetoidHom (..),
    SetoidHomEq (..),
    SetoidOp (..),
    SndP,
    YonedaObj,
    applySHSpec,
 )
import Data.Decision (Void)
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Prelude

-- ---------------------------------------------------------------------------
-- Fixtures for Sheaf and Setoid CCC / SplitMono tests
-- ---------------------------------------------------------------------------

type family AndBool (x :: Bool) (y :: Bool) :: Bool where
    AndBool True y = y
    AndBool False _ = False

data BoolAndTag

type instance
    ApplySetoidTag BoolAndTag (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid Bool)) (DiscreteSetoid Bool) p =
        AndBool (FstP p) (SndP p)

boolAndEvalAux :: foreach (x :: Bool) -> foreach (y :: Bool) -> Inspect (AndBool x y)
boolAndEvalAux True y = Reveal y Refl
boolAndEvalAux False _ = Reveal False Refl

boolAndEval ::
    foreach (p :: (Bool, Bool)) ->
    Inspect (AndBool (FstP p) (SndP p))
boolAndEval (x, y) = boolAndEvalAux x y

boolAndRespects ::
    foreach (p1 :: (Bool, Bool)) ->
    foreach (p2 :: (Bool, Bool)) ->
    EqS (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid Bool)) p1 p2 ->
    EqS (DiscreteSetoid Bool) (AndBool (FstP p1) (SndP p1)) (AndBool (FstP p2) (SndP p2))
boolAndRespects _ _ (MkEqS (MkProdSetoidEq (MkEqS Refl) (MkEqS Refl))) =
    MkEqS Refl

boolAndOp :: SetoidOp BoolAndTag (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid Bool)) (DiscreteSetoid Bool)
boolAndOp = MkSetoidOp (\p -> boolAndEval p) (\p1 p2 eq -> boolAndRespects p1 p2 eq)

data BoolUnitPairTag

type instance
    ApplySetoidTag BoolUnitPairTag (DiscreteSetoid Bool) (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())) b =
        '(b, '())

boolUnitPairOp :: SetoidOp BoolUnitPairTag (DiscreteSetoid Bool) (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ()))
boolUnitPairOp =
    MkSetoidOp
        (\b -> Reveal (b, ()) Refl)
        (\_ _ (MkEqS Refl) -> MkEqS (MkProdSetoidEq (MkEqS Refl) (MkEqS Refl)))

data BoolUnitFstTag

type instance
    ApplySetoidTag BoolUnitFstTag (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())) (DiscreteSetoid Bool) p =
        FstP p

boolUnitFstEval ::
    foreach (p :: (Bool, ())) ->
    Inspect (FstP p)
boolUnitFstEval (b, _) = Reveal b Refl

boolUnitFstOp :: SetoidOp BoolUnitFstTag (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())) (DiscreteSetoid Bool)
boolUnitFstOp =
    MkSetoidOp
        (\p -> boolUnitFstEval p)
        (\_ _ (MkEqS (MkProdSetoidEq eqB _)) -> eqB)

-- Proper split monomorphism () -> Bool sending () to True, retracted by const ().
data UnitTrueTag

type instance
    ApplySetoidTag UnitTrueTag (DiscreteSetoid ()) (DiscreteSetoid Bool) _ =
        'True

unitTrueOp :: SetoidOp UnitTrueTag (DiscreteSetoid ()) (DiscreteSetoid Bool)
unitTrueOp =
    MkSetoidOp
        (\_ -> Reveal True Refl)
        (\_ _ (MkEqS Refl) -> MkEqS Refl)

data BoolConstUnitTag

type instance
    ApplySetoidTag BoolConstUnitTag (DiscreteSetoid Bool) (DiscreteSetoid ()) _ =
        '()

boolConstUnitOp :: SetoidOp BoolConstUnitTag (DiscreteSetoid Bool) (DiscreteSetoid ())
boolConstUnitOp =
    MkSetoidOp
        (\_ -> Reveal () Refl)
        (\_ _ (MkEqS Refl) -> MkEqS Refl)

unitRefl :: foreach (u :: ()) -> '() :~: u
unitRefl () = Refl

data UnitFalseTag

type instance
    ApplySetoidTag UnitFalseTag (DiscreteSetoid ()) (DiscreteSetoid Bool) _ =
        'False

unitFalseOp :: SetoidOp UnitFalseTag (DiscreteSetoid ()) (DiscreteSetoid Bool)
unitFalseOp =
    MkSetoidOp
        (\_ -> Reveal False Refl)
        (\_ _ (MkEqS Refl) -> MkEqS Refl)

-- Trivial pretopology whose sole eligible covering family on any object is MaximalFam.
data TrivPretop
data MaximalFam

type instance CovFamMem MaximalFam (PreorderMor LE) c b u = ()
type instance IsCovFam TrivPretop (PreorderMor LE) c famTag = (famTag :~: MaximalFam)

trivPretopToTop :: GrothendieckTopology (PretopTag TrivPretop) (PreorderMor LE)
trivPretopToTop =
    pretopologyToTopology
        ( MkGrothendieckPretopology
            (MkPretopCovering @MaximalFam Refl (MkSieveSub (\_ _ -> ())))
            ( \g _ (MkPretopCovering Refl (MkSieveSub sub)) ->
                MkPretopCovering @MaximalFam
                    Refl
                    ( MkSieveSub
                        ( \h _ ->
                            case idSpec @_ @(PreorderMor LE) of
                                Reveal idC Refl ->
                                    case compSpec @_ @(PreorderMor LE) g h of
                                        Reveal gh Refl -> sub gh (MkInGenSieve (Reveal idC Refl) () (Reveal gh Refl) (MkEqMor MkThinEq))
                        )
                    )
            )
            ( \_ (MkSieve rCong _) (MkPretopCovering Refl (MkSieveSub subS)) covR ->
                MkPretopCovering @MaximalFam
                    Refl
                    ( MkSieveSub
                        ( \f _ ->
                            case idSpec @_ @(PreorderMor LE) of
                                Reveal idC Refl ->
                                    case covR f (subS f (MkInGenSieve (Reveal idC Refl) () (Reveal f Refl) (MkEqMor MkThinEq))) of
                                        MkPretopCovering Refl (MkSieveSub subR) ->
                                            case idSpec @_ @(PreorderMor LE) of
                                                Reveal idA Refl ->
                                                    case compSpec @_ @(PreorderMor LE) f idA of
                                                        Reveal fId Refl ->
                                                            rCong
                                                                fId
                                                                f
                                                                (MkEqMor MkThinEq)
                                                                (subR idA (MkInGenSieve (Reveal idA Refl) () (Reveal idA Refl) (MkEqMor MkThinEq)))
                        )
                    )
            )
        )

-- ---------------------------------------------------------------------------
-- 1. Sieves, topologies, and sites
-- ---------------------------------------------------------------------------

checkSievesHelper ::
    foreach (m01 :: PreorderMor LE Zero (Succ Zero)) ->
    foreach (m12 :: PreorderMor LE (Succ Zero) (Succ (Succ Zero))) ->
    Bool
checkSievesHelper m01 m12 =
    let sMax :: Sieve MaximalSieve (PreorderMor LE) (Succ (Succ Zero))
        sMax = maximalSieve
        sieveEqOk =
            case sieveEqTrans (sieveEqRefl :: SieveEq MaximalSieve MaximalSieve (PreorderMor LE) (Succ (Succ Zero))) (sieveEqSym (pullbackSieveId sMax)) of
                MkSieveEq (MkSieveSub f1) (MkSieveSub f2) ->
                    case (f1 m12 (), f2 m12 ()) of
                        ((), ()) -> True
        pbCompOk =
            case pullbackSieveComp m12 m01 sMax of
                MkSieveEq (MkSieveSub f1) _ ->
                    case idSpec @_ @(PreorderMor LE) @Zero of
                        Reveal id0 Refl -> case f1 id0 () of () -> True
        prinOk =
            case principalSieveMemSelf m12 of
                MkFactorsThrough (Reveal _ Refl) _ -> True
        subOk =
            let sub1 :: SieveSub EmptySieve MaximalSieve (PreorderMor LE) (Succ (Succ Zero))
                sub1 = sieveSubMaximal
                sub2 :: SieveSub EmptySieve MaximalSieve (PreorderMor LE) (Succ (Succ Zero))
                sub2 = emptySieveSub
             in case (sub1, sub2) of
                    (MkSieveSub _, MkSieveSub _) -> True
        trivOk =
            case trivialSite @(PreorderMor LE) of
                MkSite top ->
                    case coveringMono top sMax sMax (MkSieveSub (\_ () -> ())) (MkSieveSub (\_ () -> ())) of
                        MkSieveSub f -> case idSpec @_ @(PreorderMor LE) @(Succ (Succ Zero)) of
                            Reveal id2 Refl -> case f id2 () of () -> True
        denseOk =
            case denseSite @(PreorderMor LE) of
                MkSite (MkGrothendieckTopology covMax _ _ _) ->
                    case covMax @(Succ (Succ Zero)) of
                        MkDenseCovering d -> case d m12 of
                            MkDenseWitness (Reveal _ Refl) () -> True
        alexOk =
            case alexandrovSite of
                MkSite (MkGrothendieckTopology covMax covStab _ _) ->
                    case covStab m12 sMax covMax of
                        () -> True
        sEmptyOk =
            case (emptySieve :: Sieve EmptySieve (PreorderMor LE) (Succ (Succ Zero)), principalSieve m12, pullbackSieve m12 sMax) of
                (MkSieve _ _, MkSieve _ _, MkSieve _ _) -> True
        topOk =
            case (trivialTopology @(PreorderMor LE), denseTopology @(PreorderMor LE), alexandrovTopology) of
                (MkGrothendieckTopology _ _ _ _, MkGrothendieckTopology _ _ _ _, MkGrothendieckTopology _ _ _ _) -> True
     in sEmptyOk && topOk && sieveEqOk && pbCompOk && prinOk && subOk && trivOk && denseOk && alexOk

checkSievesAndSites :: Bool
checkSievesAndSites = checkSievesHelper (PreStep LEZero) (PreStep (LESucc LEZero))

-- ---------------------------------------------------------------------------
-- 2. Sheaves and Sh(C, J)
-- ---------------------------------------------------------------------------

checkSheavesHelper ::
    foreach (m01 :: PreorderMor LE Zero (Succ Zero)) ->
    foreach (idPSh :: PSh (PreorderMor LE) (YonedaObj (PreorderMor LE) (Succ Zero)) (YonedaObj (PreorderMor LE) (Succ Zero))) ->
    Bool
checkSheavesHelper m01 idPSh =
    let sMax :: Sieve MaximalSieve (PreorderMor LE) (Succ Zero)
        sMax = maximalSieve
        trivSheaf :: IsSheaf TrivialTop (PreorderMor LE) (YonedaObj (PreorderMor LE) (Succ Zero))
        trivSheaf = everyPresheafIsTrivialSheaf
        alexSheaf :: IsSheaf AlexandrovTop (PreorderMor LE) (YonedaObj (PreorderMor LE) (Succ Zero))
        alexSheaf = everyPresheafIsAlexandrovSheaf
        trivGlueOk =
            case trivSheaf of
                MkIsSheaf glue ->
                    case idSpec @_ @(PreorderMor LE) @(Succ Zero) of
                        Reveal id1 Refl ->
                            case glue @(Succ Zero) @MaximalSieve sMax (MkSieveSub (\_ () -> ())) (sectionMatchingFamily id1) of
                                MkAmalgamation (Reveal _ Refl) res _ ->
                                    case res m01 () of
                                        MkEqS _ -> True
        alexSepOk =
            case sheafIsSeparated alexSheaf of
                MkIsSeparated sep ->
                    case idSpec @_ @(PreorderMor LE) @(Succ Zero) of
                        Reveal id1 Refl ->
                            case sep @(Succ Zero) @MaximalSieve sMax () id1 id1 (\_ _ -> sRefl) of
                                MkEqS _ -> True
        isoPresOk =
            case idSpec @_ @(PSh (PreorderMor LE)) @(YonedaObj (PreorderMor LE) (Succ Zero)) of
                Reveal idP Refl ->
                    let idIso :: GenCatIso (PSh (PreorderMor LE)) (YonedaObj (PreorderMor LE) (Succ Zero)) (YonedaObj (PreorderMor LE) (Succ Zero))
                        idIso = MkGenCatIso (Pair idP (Pair idP (MkIsGenCatIso (idLeftE idP) (idLeftE idP))))
                     in case sheafIsoPreserved alexSheaf idIso of
                            MkIsSheaf _ -> True
        shCatOk =
            case sheafInclFullAndFaithful @TrivialTop @(PreorderMor LE) of
                MkFullAndFaithful (MkIsFull full) (MkIsFaithful faith) ->
                    case full @(YonedaObj (PreorderMor LE) (Succ Zero)) @(YonedaObj (PreorderMor LE) (Succ Zero)) idPSh of
                        MkFullPreimage k ->
                            k (\m eq -> case faith m (MkSh idPSh) eq of MkEqMor _ -> True)
     in trivGlueOk && alexSepOk && isoPresOk && shCatOk

checkSheaves :: Bool
checkSheaves = checkSheavesHelper (PreStep LEZero) PShId

-- ---------------------------------------------------------------------------
-- 3. Monomorphisms and finite limits
-- ---------------------------------------------------------------------------

checkMonosHelper ::
    foreach (idB :: SetoidHom (DiscreteSetoid Bool) (DiscreteSetoid Bool)) ->
    (idB :~: SetoidId) ->
    foreach (idU :: SetoidHom (DiscreteSetoid ()) (DiscreteSetoid ())) ->
    Bool
checkMonosHelper idB Refl idU =
    let idMono :: IsMono SetoidHom (DiscreteSetoid Bool) (DiscreteSetoid Bool) SetoidId
        idMono = idIsMono
        compMono = compIsMono idB idB (isoIsMono idB idB (MkIsGenCatIso (idLeftE idB) (idLeftE idB))) (isoIsMono idB idB (MkIsGenCatIso (idLeftE idB) (idLeftE idB)))
        termMono = terminalDomainIsMono setoidTerminal idU
        eqMonoOk =
            case setoidEqualizer idB idB of
                MkEqualizerAt eq ->
                    let _ = equalizerIsMono idB idB eq
                     in True
        pbMonoOk =
            case setoidPullback idB idB of
                MkPullbackAt pb ->
                    let _ = pullbackPreservesMono idB idB pb (isoIsMono idB idB (MkIsGenCatIso (idLeftE idB) (idLeftE idB)))
                     in True
        diagMonoOk =
            case setoidProduct @(DiscreteSetoid Bool) @(DiscreteSetoid Bool) of
                MkBinProductAt prod@(MkBinProduct _ _ univ) ->
                    case univ @(DiscreteSetoid Bool) idB idB of
                        MkProductMediator (Reveal delta Refl) eq1 _ _ ->
                            let _ = diagIsMono prod delta (eq1 ~== eqRefl)
                             in True
        finLimPbOk =
            case finiteLimitsGivePullbacks setoidHasFiniteLimits idB idB of
                MkSomePullback (MkPullback _ _ _ univ) ->
                    case univ @(DiscreteSetoid Bool) idB idB eqRefl of
                        MkPullbackMediator (Reveal _ Refl) _ _ _ -> True
        basicMonoOk =
            case (idMono, compMono, termMono) of
                (MkIsMono _, MkIsMono _, MkIsMono _) -> True
     in basicMonoOk && eqMonoOk && pbMonoOk && diagMonoOk && finLimPbOk

checkMonosAndLimits :: Bool
checkMonosAndLimits =
    case idSpec @_ @SetoidHom @(DiscreteSetoid Bool) of
        Reveal idB Refl -> case idSpec @_ @SetoidHom @(DiscreteSetoid ()) of
            Reveal idU Refl -> checkMonosHelper idB Refl idU

-- ---------------------------------------------------------------------------
-- 4. Exponentials and Cartesian closed structure on SetoidHom
-- ---------------------------------------------------------------------------

checkSetoidCCCHelper ::
    foreach (andH :: SetoidHom (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid Bool)) (DiscreteSetoid Bool)) ->
    foreach (idB :: SetoidHom (DiscreteSetoid Bool) (DiscreteSetoid Bool)) ->
    Bool
checkSetoidCCCHelper andH idB =
    let cccOk =
            case setoidCCC of
                MkCCC _ mkProd mkExp ->
                    case mkProd @(DiscreteSetoid Bool) @(DiscreteSetoid Bool) of
                        MkSomeBinProduct _ ->
                            case setoidProduct @(DiscreteSetoid Bool) @(DiscreteSetoid Bool) of
                                MkBinProductAt prodBB ->
                                    case mkExp @(DiscreteSetoid Bool) @(DiscreteSetoid Bool) of
                                        MkSomeExponential exp1@(MkExponential _ (Reveal evM Refl) univ) ->
                                            case setoidExponential @(DiscreteSetoid Bool) @(DiscreteSetoid Bool) of
                                                MkSomeExponential exp2 ->
                                                    let isoOk =
                                                            case exponentialUnique exp1 exp2 of
                                                                MkGenCatIso (Pair _ (Pair _ (MkIsGenCatIso _ _))) -> True
                                                        curryOk =
                                                            case univ prodBB andH of
                                                                MkExpMediator (Reveal _ Refl) (Reveal lamProd Refl) _ _ (MkEqMor (MkSetoidHomEq betaEq)) _ ->
                                                                    case applySHSpec lamProd (True, False) of
                                                                        Reveal p Refl ->
                                                                            case (applySHSpec evM p, betaEq (True, True), betaEq (True, False)) of
                                                                                (Reveal r Refl, MkEqS Refl, MkEqS Refl) -> r == False
                                                     in isoOk && curryOk
        directExpOk =
            case MkExpHom (Reveal idB Refl) of
                MkExpHom (Reveal _ Refl) -> True
     in cccOk && directExpOk

{-# NOINLINE withTestOp #-}
withTestOp ::
    forall {tag :: Type} {s :: Type} {t :: Type} {r :: Type}.
    SetoidOp tag s t ->
    (forall (op' :: SetoidOp tag s t). foreach (m :: SetoidHom s t) -> (m :~: SetoidBase op') -> r) ->
    r
withTestOp op k = case Reveal op Refl of
    Reveal op' Refl -> k (SetoidBase op') Refl

checkSetoidCCC :: Bool
checkSetoidCCC =
    withTestOp
        boolAndOp
        ( \andH Refl ->
            case idSpec @_ @SetoidHom @(DiscreteSetoid Bool) of
                Reveal idB Refl -> checkSetoidCCCHelper andH idB
        )

-- ---------------------------------------------------------------------------
-- 5. Heyting algebras, Boolean formulas, PropSetoid, and SplitMono
-- ---------------------------------------------------------------------------

checkSplitMonoHelper ::
    forall (opM :: SetoidOp BoolUnitPairTag (DiscreteSetoid Bool) (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())))
           (opR :: SetoidOp BoolUnitFstTag (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())) (DiscreteSetoid Bool)).
    foreach (m :: SetoidHom (DiscreteSetoid Bool) (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ()))) ->
    (m :~: SetoidBase opM) ->
    foreach (r :: SetoidHom (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())) (DiscreteSetoid Bool)) ->
    (r :~: SetoidBase opR) ->
    Bool
checkSplitMonoHelper m Refl r Refl =
    withPropTrue
        ( \ @trueM _ Refl trueEq ->
            let sm :: SplitMono (DiscreteSetoid Bool) (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())) m
                sm = MkSplitMono (Reveal r Refl) (MkEqMor (MkSetoidHomEq (\_ -> MkEqS Refl)))
                charSq :: PropCharSquare trueM (DiscreteSetoid Bool) (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())) m
                charSq = propCharMor (\ @u -> trueEq @u) m (splitMonoIsMono m sm)
                charOk =
                    case charSq of
                        MkPropCharSquare (Reveal _ Refl) (Reveal bangS Refl) (MkEqMor (MkSetoidHomEq sq)) ->
                            case sq True of
                                MkEqS (MkPropIff _ bwd) ->
                                    case trueEq @(ApplySH bangS True) of
                                        Refl ->
                                            case bwd HoldsTrue of
                                                HoldsInImage (MkInImage (Reveal _ Refl) _) -> True
                                                _ -> False
                classRes :: ClassifyResult SetoidHom (DiscreteSetoid ()) PropSetoid trueM (DiscreteSetoid Bool) (ProdSetoid (DiscreteSetoid Bool) (DiscreteSetoid ())) m
                classRes = splitMonoClassify (\ @u -> trueEq @u) m sm
                classOk =
                    case classRes of
                        MkClassifyResult (Reveal chi Refl) (Reveal bangS Refl) pb uniqChi ->
                            case uniqChi chi bangS pb of
                                MkEqMor (MkSetoidHomEq eqSelf) ->
                                    case eqSelf (True, ()) of
                                        MkEqS (MkPropIff _ _) -> True
             in charOk && classOk
        )

-- Proper split-mono inclusion () -> Bool (const True): verify True is in image,
-- False is refuted outside image via the classifying pullback, and the pullback
-- mediator factors and is unique.
checkProperSplitMonoHelper ::
    forall (opM :: SetoidOp UnitTrueTag (DiscreteSetoid ()) (DiscreteSetoid Bool))
           (opR :: SetoidOp BoolConstUnitTag (DiscreteSetoid Bool) (DiscreteSetoid ()))
           (opF :: SetoidOp UnitFalseTag (DiscreteSetoid ()) (DiscreteSetoid Bool)).
    foreach (m :: SetoidHom (DiscreteSetoid ()) (DiscreteSetoid Bool)) ->
    (m :~: SetoidBase opM) ->
    foreach (r :: SetoidHom (DiscreteSetoid Bool) (DiscreteSetoid ())) ->
    (r :~: SetoidBase opR) ->
    foreach (fFalse :: SetoidHom (DiscreteSetoid ()) (DiscreteSetoid Bool)) ->
    (fFalse :~: SetoidBase opF) ->
    Bool
checkProperSplitMonoHelper m Refl r Refl fFalse Refl =
    withPropTrue
        ( \ @trueM _ Refl trueEq ->
            let sm :: SplitMono (DiscreteSetoid ()) (DiscreteSetoid Bool) m
                sm = MkSplitMono (Reveal r Refl) (MkEqMor (MkSetoidHomEq (\u -> MkEqS (unitRefl u))))
                classRes :: ClassifyResult SetoidHom (DiscreteSetoid ()) PropSetoid trueM (DiscreteSetoid ()) (DiscreteSetoid Bool) m
                classRes = splitMonoClassify (\ @u -> trueEq @u) m sm
             in case classRes of
                    MkClassifyResult (Reveal chi Refl) (Reveal bangS Refl) pb uniqChi ->
                        let -- Exercise the classifying pullback mediator on (m, bangS).
                            pbMedOk =
                                case pb of
                                    MkPullback _ _ sq pbUniv ->
                                        case pbUniv m bangS sq of
                                            MkPullbackMediator (Reveal u Refl) eq1 eq2 uniqPb ->
                                                let med1Ok = case eq1 of
                                                        MkEqMor (MkSetoidHomEq h) -> case h () of MkEqS Refl -> True
                                                    med2Ok = case eq2 of
                                                        MkEqMor (MkSetoidHomEq h) -> case h () of MkEqS Refl -> True
                                                    uniqPbOk = case uniqPb u eq1 eq2 of
                                                        MkEqMor (MkSetoidHomEq h) -> case h () of MkEqS Refl -> True
                                                 in med1Ok && med2Ok && uniqPbOk
                            -- Refute False being classified as True: any square chi . fFalse == true . bangS
                            -- factors fFalse through m, forcing True == False (Void).
                            rejectFalse ::
                                EqMor
                                    SetoidHom
                                    (DiscreteSetoid ())
                                    PropSetoid
                                    (CompMor SetoidHom (DiscreteSetoid ()) (DiscreteSetoid Bool) PropSetoid chi fFalse)
                                    (CompMor SetoidHom (DiscreteSetoid ()) (DiscreteSetoid ()) PropSetoid trueM bangS) ->
                                Void
                            rejectFalse falseSq =
                                case pb of
                                    MkPullback _ _ _ pbUniv ->
                                        case pbUniv fFalse bangS falseSq of
                                            MkPullbackMediator _ (MkEqMor (MkSetoidHomEq eqMF)) _ _ ->
                                                case eqMF () of
                                                    MkEqS contra -> case contra of {}
                            uniqChiOk =
                                case uniqChi chi bangS pb of
                                    MkEqMor (MkSetoidHomEq eqSelf) ->
                                        case eqSelf True of
                                            MkEqS (MkPropIff _ _) -> True
                         in case rejectFalse of
                                _ -> pbMedOk && uniqChiOk
        )

checkHeytingAndProp :: Bool
checkHeytingAndProp =
    let bA = BLit True
        bB = BLit False
        bForm = BImp (BAnd bA (BOr bB bA)) bA
        bDecOk =
            case bDecide bForm of
                Left _ -> True
                Right _ -> False
        bClassOk =
            case (boolExcludedMiddle bForm, boolDoubleNegElim bForm) of
                (MkBoolLE _, MkBoolLE _) -> True
        bHeytingOk =
            case ( heytingModusPonens @('BLit 'True) @('BLit 'False) boolHeytingAlgebra
                 , heytingDoubleNegIntro @('BLit 'True) boolHeytingAlgebra
                 , heytingTripleNeg @('BLit 'True) boolHeytingAlgebra
                 , heytingNonContradiction @('BLit 'True) boolHeytingAlgebra
                 , heytingDeMorganOr @('BLit 'True) @('BLit 'False) boolHeytingAlgebra
                 , heytingDeMorganAndWeak @('BLit 'True) @('BLit 'False) boolHeytingAlgebra
                 , heytingContrapositive boolHeytingAlgebra (MkBoolLE (\v -> v) :: BoolLE ('BLit 'True) ('BLit 'True))
                 , heytingMeetDistributesOverJoin @('BLit 'True) @('BLit 'False) @('BLit 'True) boolHeytingAlgebra
                 ) of
                (MkBoolLE _, MkBoolLE _, MkHEquiv _ _, MkBoolLE _, MkHEquiv _ _, MkBoolLE _, MkBoolLE _, MkHEquiv _ _) -> True
        pHeytingOk =
            case ( heytingModusPonens @'PropTrue @'PropFalse propHeytingAlgebra
                 , heytingDoubleNegIntro @'PropTrue propHeytingAlgebra
                 , heytingTripleNeg @'PropTrue propHeytingAlgebra
                 , heytingNonContradiction @'PropTrue propHeytingAlgebra
                 , heytingDeMorganOr @'PropTrue @'PropFalse propHeytingAlgebra
                 , heytingDeMorganAndWeak @'PropTrue @'PropFalse propHeytingAlgebra
                 , heytingContrapositive propHeytingAlgebra (MkPropEntails (\h -> h) :: PropEntails 'PropTrue 'PropTrue)
                 , heytingMeetDistributesOverJoin @'PropTrue @'PropFalse @'PropTrue propHeytingAlgebra
                 ) of
                (MkPropEntails _, MkPropEntails _, MkHEquiv _ _, MkPropEntails _, MkHEquiv _ _, MkPropEntails _, MkPropEntails _, MkHEquiv _ _) -> True
        splitMonoOk =
            withTestOp
                boolUnitPairOp
                ( \m Refl ->
                    withTestOp
                        boolUnitFstOp
                        (\r Refl -> checkSplitMonoHelper m Refl r Refl)
                )
        properSplitMonoOk =
            withTestOp
                unitTrueOp
                ( \m Refl ->
                    withTestOp
                        boolConstUnitOp
                        ( \r Refl ->
                            withTestOp
                                unitFalseOp
                                (\fFalse Refl -> checkProperSplitMonoHelper m Refl r Refl fFalse Refl)
                        )
                )
        pretopOk =
            case trivPretopToTop of
                MkGrothendieckTopology jMax _ _ _ ->
                    case jMax @(Succ Zero) of
                        MkPretopCovering Refl (MkSieveSub sub) ->
                            case idSpec @_ @(PreorderMor LE) @(Succ Zero) of
                                Reveal id1 Refl ->
                                    case sub id1 (MkInGenSieve (Reveal id1 Refl) () (Reveal id1 Refl) (MkEqMor MkThinEq)) of
                                        () -> True
        _ = (Dict :: Dict (BoolHeyting ~ BoolHeyting), Dict :: Dict (PropHeyting ~ PropHeyting), Dict :: Dict (PropSetoid ~ PropSetoid))
     in bDecOk && bClassOk && bHeytingOk && pHeytingOk && splitMonoOk && properSplitMonoOk && pretopOk

-- ---------------------------------------------------------------------------
-- 6. Elementary topos and internal logic on UnitCat
-- ---------------------------------------------------------------------------

checkElementaryTopos :: Bool
checkElementaryTopos =
    let subUniqOk =
            case subobjectClassifierUnique unitSubobjectClassifier unitSubobjectClassifier of
                MkGenCatIso (Pair _ (Pair _ (MkIsGenCatIso (MkEqMor MkUnitCatEq) (MkEqMor MkUnitCatEq)))) -> True
        eqOk =
            case toposEquality @'() unitElementaryTopos of
                MkToposEqResult _ (Reveal _ Refl) (MkClassifyResult (Reveal _ Refl) _ _ _) -> True
        andOk =
            case toposAnd unitElementaryTopos of
                MkToposBinaryOp _ (Reveal _ Refl) (MkClassifyResult (Reveal _ Refl) _ _ _) -> True
        impOk =
            case toposImp unitElementaryTopos of
                MkToposBinaryOp _ (Reveal _ Refl) (MkClassifyResult (Reveal _ Refl) _ _ _) -> True
        powOk =
            case toposPowerObj @'() unitElementaryTopos of
                MkToposPowerResult (MkSomeExponential (MkExponential _ (Reveal _ Refl) _)) -> True
     in subUniqOk && eqOk && andOk && impOk && powOk

checkToposTheory :: Bool
checkToposTheory =
    checkSievesAndSites
        && checkSheaves
        && checkMonosAndLimits
        && checkSetoidCCC
        && checkHeytingAndProp
        && checkElementaryTopos
