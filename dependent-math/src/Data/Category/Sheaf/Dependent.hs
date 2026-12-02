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

{- | Grothendieck sites, sieves, matching families, separated presheaves, and
sheaves in Dependent Haskell: sieves ('Sieve') with maximal, empty, principal,
and pullback sieves ('MaximalSieve', 'EmptySieve', 'PrincipalSieve',
'PullbackSieve') and functoriality of sieve pullback; Grothendieck
pretopologies ('GrothendieckPretopology') and topologies
('GrothendieckTopology'); sites ('Site'); matching families ('MatchingFamily'),
amalgamations ('Amalgamation'), separated presheaves ('IsSeparated'), and
sheaves ('IsSheaf') with proofs that every sheaf is separated and that
isomorphic presheaves preserve the sheaf condition; the category of sheaves
('Sh') with its full and faithful inclusion into presheaves ('SheafInclF');
and concrete verified sites (the trivial topology where every presheaf is a
sheaf, the dense/double-negation topology, and the Alexandrov site on
@PreorderMor LE@).
-}
module Data.Category.Sheaf.Dependent (
    -- * Sieves and sieve operations
    SieveMem,
    Sieve (..),
    SieveSub (..),
    sieveSubRefl,
    sieveSubTrans,
    SieveEq (..),
    sieveEqRefl,
    sieveEqSym,
    sieveEqTrans,
    MaximalSieve,
    maximalSieve,
    sieveSubMaximal,
    EmptySieve,
    emptySieve,
    emptySieveSub,
    PullbackSieve,
    pullbackSieve,
    pullbackSieveMono,
    pullbackSieveId,
    pullbackSieveComp,
    FactorsThrough (..),
    PrincipalSieve,
    principalSieve,
    principalSieveMemSelf,

    -- * Grothendieck topologies, pretopologies, and sites
    IsCovering,
    GrothendieckTopology (..),
    coveringMono,
    Site (..),
    CovFamMem,
    IsCovFam,
    InGenSieve (..),
    GeneratedSieve,
    generatedSieve,
    GrothendieckPretopology (..),
    PretopCovering (..),
    PretopTag,
    pretopologyToTopology,

    -- * Matching families, amalgamations, separated presheaves, and sheaves
    MatchVal,
    MatchingFamily (..),
    Amalgamation (..),
    IsSeparated (..),
    IsSheaf (..),
    SectionMatchTag,
    sectionMatchingFamily,
    sheafIsSeparated,
    IsoMatchTag,
    sheafIsoPreserved,

    -- * Category of sheaves and inclusion into presheaves
    SheafObj (..),
    Sh (..),
    UnSh,
    ShEq (..),
    SheafInclF,
    sheafInclFull,
    sheafInclFaithful,
    sheafInclFullAndFaithful,

    -- * Concrete verified sites and sheaf theorems
    TrivialTop,
    trivialTopology,
    trivialSite,
    everyPresheafIsTrivialSheaf,
    DenseWitness (..),
    DenseCovering (..),
    DenseTop,
    denseTopology,
    denseSite,
    AlexandrovTop,
    alexandrovTopology,
    alexandrovSite,
    everyPresheafIsAlexandrovSheaf,
) where

import Data.Category.Dependent (CompMor, IdMor, MorEq, PreorderMor (..))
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
    IsFaithful (..),
    IsFull (..),
    IsGenCatIso (..),
    OpCat (..),
    OpCatEq (..),
    PropagatesObj (..),
    compCongL,
    compCongR,
    (~==),
 )
import Data.Category.Yoneda.Dependent (
    ApplySH,
    EqS (..),
    EvalPShAct,
    IsSetoid (..),
    PSh (..),
    PShEq (..),
    SCarrier,
    SetoidHom (..),
    SetoidHomEq (..),
    applySHSpec,
    evalPShActSpec,
    pshNaturality,
    pshRespects,
    (~==~),
 )
import Data.Decision (Void, absurd)
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Prelude ()

{- Note [Sieves and sheaves without function extensionality]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A sieve on object @c@ in a setoid-enriched category @homC@ is represented by a
tag @sTag :: Type@ together with an open type family
@SieveMem sTag homC c a f :: Type@ witnessing that @f :: homC a c@ belongs to
the sieve. 'Sieve' packages closure under morphism equivalence ('EqMor') and
closure under precomposition.

A 'MatchingFamily' for a presheaf @p :: C^op -> Setoid@ over a sieve @S@ on @c@
similarly indexes its sections by a tag @mTag :: Type@ and an open type family
@MatchVal mTag homC p c a f :: SCarrier (FObj p a)@. This avoids function
extensionality and avoids higher-order type-level lambdas while keeping every
compatibility law and amalgamation witness constructive and executable.
-}

-- ---------------------------------------------------------------------------
-- Sieves and sieve operations
-- ---------------------------------------------------------------------------

-- | Membership evidence that morphism @f :: homC a c@ belongs to sieve @sTag@ on @c@.
type SieveMem ::
    forall {objC}.
    Type ->
    forall (homC :: objC -> objC -> Type) ->
    forall (c :: objC) ->
    forall (a :: objC) ->
    homC a c ->
    Type
type family SieveMem sTag homC c a f

-- | A sieve on object @c@ in @homC@: a right ideal of morphisms into @c@ respecting 'EqMor'.
data Sieve (sTag :: Type) (homC :: objC -> objC -> Type) (c :: objC) where
    MkSieve ::
        forall {objC} {sTag :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
        (GenCat homC, CatObj homC c) =>
        ( forall (a :: objC).
          (CatObj homC a) =>
          foreach (f :: homC a c) ->
          foreach (g :: homC a c) ->
          EqMor homC a c f g ->
          SieveMem sTag homC c a f ->
          SieveMem sTag homC c a g
        ) ->
        ( forall (a :: objC) (b :: objC).
          (CatObj homC a, CatObj homC b) =>
          foreach (f :: homC a c) ->
          foreach (h :: homC b a) ->
          SieveMem sTag homC c a f ->
          SieveMem sTag homC c b (CompMor homC b a c f h)
        ) ->
        Sieve sTag homC c

-- | Inclusion @s1 <= s2@ between two sieves on object @c@.
data SieveSub (s1 :: Type) (s2 :: Type) (homC :: objC -> objC -> Type) (c :: objC) where
    MkSieveSub ::
        forall {objC} {s1 :: Type} {s2 :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
        ( forall (a :: objC).
          (CatObj homC a) =>
          foreach (f :: homC a c) ->
          SieveMem s1 homC c a f ->
          SieveMem s2 homC c a f
        ) ->
        SieveSub s1 s2 homC c

-- | Reflexivity of sieve inclusion.
sieveSubRefl ::
    forall {objC} {s :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    SieveSub s s homC c
sieveSubRefl = MkSieveSub (\_ m -> m)

-- | Transitivity of sieve inclusion.
sieveSubTrans ::
    forall {objC} {s1 :: Type} {s2 :: Type} {s3 :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    SieveSub s1 s2 homC c ->
    SieveSub s2 s3 homC c ->
    SieveSub s1 s3 homC c
sieveSubTrans (MkSieveSub f12) (MkSieveSub f23) =
    MkSieveSub (\f m -> f23 f (f12 f m))

-- | Mutual inclusion (extensional equivalence) between two sieves on @c@.
data SieveEq (s1 :: Type) (s2 :: Type) (homC :: objC -> objC -> Type) (c :: objC) where
    MkSieveEq ::
        forall {objC} {s1 :: Type} {s2 :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
        SieveSub s1 s2 homC c ->
        SieveSub s2 s1 homC c ->
        SieveEq s1 s2 homC c

-- | Reflexivity of sieve equivalence.
sieveEqRefl ::
    forall {objC} {s :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    SieveEq s s homC c
sieveEqRefl = MkSieveEq sieveSubRefl sieveSubRefl

-- | Symmetry of sieve equivalence.
sieveEqSym ::
    forall {objC} {s1 :: Type} {s2 :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    SieveEq s1 s2 homC c ->
    SieveEq s2 s1 homC c
sieveEqSym (MkSieveEq sub12 sub21) = MkSieveEq sub21 sub12

-- | Transitivity of sieve equivalence.
sieveEqTrans ::
    forall {objC} {s1 :: Type} {s2 :: Type} {s3 :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    SieveEq s1 s2 homC c ->
    SieveEq s2 s3 homC c ->
    SieveEq s1 s3 homC c
sieveEqTrans (MkSieveEq a12 a21) (MkSieveEq b23 b32) =
    MkSieveEq (sieveSubTrans a12 b23) (sieveSubTrans b32 a21)

-- | Tag for the maximal sieve on @c@ containing every morphism into @c@.
data MaximalSieve

type instance SieveMem MaximalSieve _ _ _ _ = ()

-- | Construct the maximal sieve on any object @c@.
maximalSieve ::
    forall {objC} {homC :: objC -> objC -> Type} {c :: objC}.
    (GenCat homC, CatObj homC c) =>
    Sieve MaximalSieve homC c
maximalSieve = MkSieve (\_ _ _ () -> ()) (\_ _ () -> ())

-- | Every sieve on @c@ is contained in 'MaximalSieve'.
sieveSubMaximal ::
    forall {objC} {s :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    SieveSub s MaximalSieve homC c
sieveSubMaximal = MkSieveSub (\_ _ -> ())

-- | Tag for the empty sieve on @c@ containing no morphisms.
data EmptySieve

type instance SieveMem EmptySieve _ _ _ _ = Void

-- | Construct the empty sieve on any object @c@.
emptySieve ::
    forall {objC} {homC :: objC -> objC -> Type} {c :: objC}.
    (GenCat homC, CatObj homC c) =>
    Sieve EmptySieve homC c
emptySieve = MkSieve (\_ _ _ v -> absurd v) (\_ _ v -> absurd v)

-- | 'EmptySieve' is contained in every sieve on @c@.
emptySieveSub ::
    forall {objC} {s :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    SieveSub EmptySieve s homC c
emptySieveSub = MkSieveSub (\_ v -> absurd v)

-- | Tag for the pullback @g^* S@ of sieve @sTag@ on @c@ along @g :: homC d c@.
data PullbackSieve (sTag :: Type) (homC :: objC -> objC -> Type) (c :: objC) (d :: objC) (g :: homC d c)

type instance
    SieveMem (PullbackSieve sTag homC c d g) homC d a f =
        SieveMem sTag homC c a (CompMor homC a d c g f)

-- | Pull back a sieve @S@ on @c@ along a morphism @g :: homC d c@.
pullbackSieve ::
    forall {objC} {sTag :: Type} {homC :: objC -> objC -> Type} {c :: objC} {d :: objC}.
    (CatObj homC d) =>
    foreach (g :: homC d c) ->
    Sieve sTag homC c ->
    Sieve (PullbackSieve sTag homC c d g) homC d
pullbackSieve g (MkSieve sCong sClosed) =
    MkSieve
        ( \f1 f2 eqF mem -> case compSpec @_ @homC g f1 of
            Reveal gf1 Refl -> case compSpec @_ @homC g f2 of
                Reveal gf2 Refl -> sCong gf1 gf2 (compCongR g f1 f2 eqF) mem
        )
        ( \f h mem -> case compSpec @_ @homC g f of
            Reveal gf Refl -> case compSpec @_ @homC gf h of
                Reveal gfh Refl -> case compSpec @_ @homC f h of
                    Reveal fh Refl -> case compSpec @_ @homC g fh of
                        Reveal g_fh Refl -> sCong gfh g_fh (compAssocE g f h) (sClosed gf h mem)
        )

-- | Pullback of sieves is monotone with respect to sieve inclusion.
pullbackSieveMono ::
    forall {objC} {s1 :: Type} {s2 :: Type} {homC :: objC -> objC -> Type} {c :: objC} {d :: objC}.
    (GenCat homC, CatObj homC c, CatObj homC d) =>
    foreach (g :: homC d c) ->
    SieveSub s1 s2 homC c ->
    SieveSub (PullbackSieve s1 homC c d g) (PullbackSieve s2 homC c d g) homC d
pullbackSieveMono g (MkSieveSub sub) =
    MkSieveSub
        ( \f mem -> case compSpec @_ @homC g f of
            Reveal gf Refl -> sub gf mem
        )

-- | Pulling back a sieve along the identity morphism yields an equivalent sieve: @id^* S == S@.
pullbackSieveId ::
    forall {objC} {sTag :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    Sieve sTag homC c ->
    SieveEq (PullbackSieve sTag homC c c (IdMor homC c)) sTag homC c
pullbackSieveId (MkSieve sCong _) =
    case idSpec @_ @homC @c of
        Reveal idC Refl ->
            MkSieveEq
                ( MkSieveSub
                    ( \f mem -> case compSpec @_ @homC idC f of
                        Reveal idf Refl -> sCong idf f (idLeftE f) mem
                    )
                )
                ( MkSieveSub
                    ( \f mem -> case compSpec @_ @homC idC f of
                        Reveal idf Refl -> sCong f idf (eqSym (idLeftE f)) mem
                    )
                )

-- | Pulling back along a composite equals iterated pullback: @(g . h)^* S == h^* (g^* S)@.
pullbackSieveComp ::
    forall {objC} {sTag :: Type} {homC :: objC -> objC -> Type} {c :: objC} {d :: objC} {e :: objC}.
    (CatObj homC d, CatObj homC e) =>
    foreach (g :: homC d c) ->
    foreach (h :: homC e d) ->
    Sieve sTag homC c ->
    SieveEq
        (PullbackSieve sTag homC c e (CompMor homC e d c g h))
        (PullbackSieve (PullbackSieve sTag homC c d g) homC d e h)
        homC
        e
pullbackSieveComp g h (MkSieve sCong _) =
    case compSpec @_ @homC g h of
        Reveal gh Refl ->
            MkSieveEq
                ( MkSieveSub
                    ( \f mem -> case compSpec @_ @homC gh f of
                        Reveal ghf Refl -> case compSpec @_ @homC h f of
                            Reveal hf Refl -> case compSpec @_ @homC g hf of
                                Reveal g_hf Refl -> sCong ghf g_hf (compAssocE g h f) mem
                    )
                )
                ( MkSieveSub
                    ( \f mem -> case compSpec @_ @homC gh f of
                        Reveal ghf Refl -> case compSpec @_ @homC h f of
                            Reveal hf Refl -> case compSpec @_ @homC g hf of
                                Reveal g_hf Refl -> sCong g_hf ghf (eqSym (compAssocE g h f)) mem
                    )
                )

-- | Witness that @f :: homC a c@ factors through @u :: homC b c@ via some @k :: homC a b@.
data FactorsThrough (homC :: objC -> objC -> Type) (c :: objC) (b :: objC) (u :: homC b c) (a :: objC) (f :: homC a c) where
    MkFactorsThrough ::
        forall {objC} {homC :: objC -> objC -> Type} {c :: objC} {b :: objC} {u :: homC b c} {a :: objC} {f :: homC a c}
               (k :: homC a b).
        Inspect k ->
        EqMor homC a c (CompMor homC a b c u k) f ->
        FactorsThrough homC c b u a f

-- | Tag for the principal sieve on @c@ generated by a single morphism @u :: homC b c@.
data PrincipalSieve (homC :: objC -> objC -> Type) (c :: objC) (b :: objC) (u :: homC b c)

type instance
    SieveMem (PrincipalSieve homC c b u) homC c a f =
        FactorsThrough homC c b u a f

-- | Construct the principal sieve generated by @u :: homC b c@.
principalSieve ::
    forall {objC} {homC :: objC -> objC -> Type} {b :: objC} {c :: objC}.
    (GenCat homC, CatObj homC b, CatObj homC c) =>
    foreach (u :: homC b c) ->
    Sieve (PrincipalSieve homC c b u) homC c
principalSieve u =
    MkSieve
        (\_ _ eqF (MkFactorsThrough rk eqUK) -> MkFactorsThrough rk (eqUK ~== eqF))
        ( \f h (MkFactorsThrough (Reveal k Refl) eqUK) ->
            case compSpec @_ @homC k h of
                Reveal kh Refl -> case compSpec @_ @homC u k of
                    Reveal uk Refl ->
                        MkFactorsThrough
                            (Reveal kh Refl)
                            (eqSym (compAssocE u k h) ~== compCongL uk f h eqUK)
        )

-- | The generating morphism @u@ itself belongs to 'PrincipalSieve'.
principalSieveMemSelf ::
    forall {objC} {homC :: objC -> objC -> Type} {b :: objC} {c :: objC}.
    (GenCat homC, CatObj homC b, CatObj homC c) =>
    foreach (u :: homC b c) ->
    SieveMem (PrincipalSieve homC c b u) homC c b u
principalSieveMemSelf u =
    case idSpec @_ @homC @b of
        Reveal idB Refl -> MkFactorsThrough (Reveal idB Refl) (idRightE u)

-- ---------------------------------------------------------------------------
-- Grothendieck topologies, pretopologies, and sites
-- ---------------------------------------------------------------------------

-- | Evidence that sieve @sTag@ on @c@ is a covering sieve in topology @jTag@.
type IsCovering ::
    forall {objC}.
    Type ->
    (objC -> objC -> Type) ->
    objC ->
    Type ->
    Type
type family IsCovering jTag homC c sTag

{- | A Grothendieck topology @jTag@ on a setoid-enriched category @homC@,
satisfying maximality, pullback stability, transitivity (local character), and
invariance under sieve equivalence.
-}
data GrothendieckTopology (jTag :: Type) (homC :: objC -> objC -> Type) where
    MkGrothendieckTopology ::
        forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type}.
        (GenCat homC) =>
        -- | Maximality: the maximal sieve covers every object @c@.
        (forall (c :: objC). (CatObj homC c) => IsCovering jTag homC c MaximalSieve) ->
        -- | Stability: pulling back a covering sieve along any morphism @g :: d -> c@ yields a covering sieve.
        ( forall (c :: objC) (d :: objC) (sTag :: Type).
          (CatObj homC c, CatObj homC d) =>
          foreach (g :: homC d c) ->
          Sieve sTag homC c ->
          IsCovering jTag homC c sTag ->
          IsCovering jTag homC d (PullbackSieve sTag homC c d g)
        ) ->
        -- | Transitivity (local character): if @S@ covers @c@ and @f^* R@ covers @a@ for every @f :: a -> c@ in @S@, then @R@ covers @c@.
        ( forall (c :: objC) (sTag :: Type) (rTag :: Type).
          (CatObj homC c) =>
          Sieve sTag homC c ->
          Sieve rTag homC c ->
          IsCovering jTag homC c sTag ->
          ( forall (a :: objC).
            (CatObj homC a) =>
            foreach (f :: homC a c) ->
            SieveMem sTag homC c a f ->
            IsCovering jTag homC a (PullbackSieve rTag homC c a f)
          ) ->
          IsCovering jTag homC c rTag
        ) ->
        -- | Invariance under extensional equivalence of sieves.
        ( forall (c :: objC) (s1 :: Type) (s2 :: Type).
          (CatObj homC c) =>
          SieveEq s1 s2 homC c ->
          IsCovering jTag homC c s1 ->
          IsCovering jTag homC c s2
        ) ->
        GrothendieckTopology jTag homC

-- | Monotonicity of covering sieves: any sieve containing a covering sieve is itself covering.
coveringMono ::
    forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type} {c :: objC} {sTag :: Type} {rTag :: Type}.
    (CatObj homC c) =>
    GrothendieckTopology jTag homC ->
    Sieve sTag homC c ->
    Sieve rTag homC c ->
    SieveSub sTag rTag homC c ->
    IsCovering jTag homC c sTag ->
    IsCovering jTag homC c rTag
coveringMono (MkGrothendieckTopology covMax _ covTrans covEq) sSieve rSieve@(MkSieve _ rClosed) (MkSieveSub sub) covS =
    covTrans
        sSieve
        rSieve
        covS
        ( \ @a f memS ->
            covEq
                @a
                @MaximalSieve
                @(PullbackSieve rTag homC c a f)
                ( MkSieveEq
                    (MkSieveSub (\h () -> rClosed f h (sub f memS)))
                    sieveSubMaximal
                )
                (covMax @a)
        )

-- | A Grothendieck site @(C, J)@: a category with object propagation equipped with a Grothendieck topology.
data Site (jTag :: Type) (homC :: objC -> objC -> Type) where
    MkSite ::
        forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type}.
        (PropagatesObj homC) =>
        GrothendieckTopology jTag homC ->
        Site jTag homC

-- | Membership evidence that morphism @u :: homC b c@ belongs to a covering family @famTag@ on @c@.
type CovFamMem ::
    forall {objC}.
    Type ->
    forall (homC :: objC -> objC -> Type) ->
    forall (c :: objC) ->
    forall (b :: objC) ->
    homC b c ->
    Type
type family CovFamMem famTag homC c b u

-- | Witness that @f :: homC a c@ factors through some member @u :: homC b c@ of family @famTag@.
data InGenSieve (famTag :: Type) (homC :: objC -> objC -> Type) (c :: objC) (a :: objC) (f :: homC a c) where
    MkInGenSieve ::
        forall {objC} {famTag :: Type} {homC :: objC -> objC -> Type} {c :: objC} {a :: objC} {f :: homC a c}
               (b :: objC) (u :: homC b c) (k :: homC a b).
        (CatObj homC b) =>
        Inspect u ->
        CovFamMem famTag homC c b u ->
        Inspect k ->
        EqMor homC a c (CompMor homC a b c u k) f ->
        InGenSieve famTag homC c a f

-- | Tag for the sieve on @c@ generated by a morphism family @famTag@.
data GeneratedSieve (famTag :: Type)

type instance
    SieveMem (GeneratedSieve famTag) homC c a f =
        InGenSieve famTag homC c a f

-- | Any morphism family @famTag@ on @c@ generates a valid 'Sieve'.
generatedSieve ::
    forall {objC} {famTag :: Type} {homC :: objC -> objC -> Type} {c :: objC}.
    (GenCat homC, CatObj homC c) =>
    Sieve (GeneratedSieve famTag) homC c
generatedSieve =
    MkSieve
        (\_ _ eqF (MkInGenSieve ru memU rk eqUK) -> MkInGenSieve ru memU rk (eqUK ~== eqF))
        ( \f h (MkInGenSieve (Reveal u Refl) memU (Reveal k Refl) eqUK) ->
            case compSpec @_ @homC k h of
                Reveal kh Refl -> case compSpec @_ @homC u k of
                    Reveal uk Refl ->
                        MkInGenSieve
                            (Reveal u Refl)
                            memU
                            (Reveal kh Refl)
                            (eqSym (compAssocE u k h) ~== compCongL uk f h eqUK)
        )

-- | A Grothendieck pretopology (basis) @pTag@ generating a 'GrothendieckTopology'.
data GrothendieckPretopology (pTag :: Type) (homC :: objC -> objC -> Type) where
    MkGrothendieckPretopology ::
        forall {objC} {pTag :: Type} {homC :: objC -> objC -> Type}.
        (GenCat homC) =>
        -- | Identity covering family exists on every object @c@ (generating a sieve inside 'MaximalSieve').
        ( forall (c :: objC).
          (CatObj homC c) =>
          PretopCovering pTag homC c MaximalSieve
        ) ->
        -- | Pullback stability of basis-covered sieves.
        ( forall (c :: objC) (d :: objC) (sTag :: Type).
          (CatObj homC c, CatObj homC d) =>
          foreach (g :: homC d c) ->
          Sieve sTag homC c ->
          PretopCovering pTag homC c sTag ->
          PretopCovering pTag homC d (PullbackSieve sTag homC c d g)
        ) ->
        -- | Local character / transitivity of basis-covered sieves.
        ( forall (c :: objC) (sTag :: Type) (rTag :: Type).
          (CatObj homC c) =>
          Sieve sTag homC c ->
          Sieve rTag homC c ->
          PretopCovering pTag homC c sTag ->
          ( forall (a :: objC).
            (CatObj homC a) =>
            foreach (f :: homC a c) ->
            SieveMem sTag homC c a f ->
            PretopCovering pTag homC a (PullbackSieve rTag homC c a f)
          ) ->
          PretopCovering pTag homC c rTag
        ) ->
        GrothendieckPretopology pTag homC

-- | Evidence that family tag @famTag@ is an eligible covering family on @c@ in pretopology @pTag@.
type IsCovFam ::
    forall {objC}.
    Type ->
    (objC -> objC -> Type) ->
    objC ->
    Type ->
    Type
type family IsCovFam pTag homC c famTag

-- | Evidence that sieve @sTag@ on @c@ contains the sieve generated by an eligible covering family of pretopology @pTag@.
data PretopCovering (pTag :: Type) (homC :: objC -> objC -> Type) (c :: objC) (sTag :: Type) where
    MkPretopCovering ::
        forall {objC} {pTag :: Type} {homC :: objC -> objC -> Type} {c :: objC} {sTag :: Type} (famTag :: Type).
        IsCovFam pTag homC c famTag ->
        SieveSub (GeneratedSieve famTag) sTag homC c ->
        PretopCovering pTag homC c sTag

-- | Topology tag generated by a 'GrothendieckPretopology' @pTag@.
data PretopTag (pTag :: Type)

type instance
    IsCovering (PretopTag pTag) homC c sTag =
        PretopCovering pTag homC c sTag

-- | Convert a 'GrothendieckPretopology' into its generated 'GrothendieckTopology'.
pretopologyToTopology ::
    forall {objC} {pTag :: Type} {homC :: objC -> objC -> Type}.
    GrothendieckPretopology pTag homC ->
    GrothendieckTopology (PretopTag pTag) homC
pretopologyToTopology (MkGrothendieckPretopology pMax pStab pTrans) =
    MkGrothendieckTopology
        pMax
        pStab
        pTrans
        (\(MkSieveEq sub12 _) (MkPretopCovering famCov subFam) -> MkPretopCovering famCov (sieveSubTrans subFam sub12))

-- ---------------------------------------------------------------------------
-- Matching families, amalgamations, separated presheaves, and sheaves
-- ---------------------------------------------------------------------------

-- | Section assigned by matching family @mTag@ to morphism @f :: homC a c@ in presheaf @p@.
type MatchVal ::
    forall {objC}.
    Type ->
    forall (homC :: objC -> objC -> Type) ->
    forall (p :: Type) ->
    forall (c :: objC) ->
    forall (a :: objC) ->
    homC a c ->
    SCarrier (FObj p a)
type family MatchVal mTag homC p c a f

-- | A matching (compatible) family for presheaf @p@ over sieve @sTag@ on object @c@.
data MatchingFamily (mTag :: Type) (sTag :: Type) (homC :: objC -> objC -> Type) (p :: Type) (c :: objC) where
    MkMatchingFamily ::
        forall {objC} {mTag :: Type} {sTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {c :: objC}.
        (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom, CatObj homC c) =>
        -- | Runtime section value paired with its 'MatchVal' witness.
        ( forall (a :: objC).
          (CatObj homC a) =>
          foreach (f :: homC a c) ->
          SieveMem sTag homC c a f ->
          Inspect (MatchVal mTag homC p c a f)
        ) ->
        -- | Invariance under morphism equivalence @f == g@.
        ( forall (a :: objC).
          (CatObj homC a) =>
          foreach (f :: homC a c) ->
          foreach (g :: homC a c) ->
          EqMor homC a c f g ->
          SieveMem sTag homC c a f ->
          SieveMem sTag homC c a g ->
          EqS (FObj p a) (MatchVal mTag homC p c a f) (MatchVal mTag homC p c a g)
        ) ->
        -- | Compatibility under precomposition: @(x_f)|_h == x_{f . h}@.
        ( forall (a :: objC) (b :: objC).
          (CatObj homC a, CatObj homC b) =>
          foreach (f :: homC a c) ->
          foreach (h :: homC b a) ->
          SieveMem sTag homC c a f ->
          SieveMem sTag homC c b (CompMor homC b a c f h) ->
          EqS
            (FObj p b)
            (ApplySH (FMap p (OpCat homC) SetoidHom a b (MkOpCat h)) (MatchVal mTag homC p c a f))
            (MatchVal mTag homC p c b (CompMor homC b a c f h))
        ) ->
        MatchingFamily mTag sTag homC p c

-- | Unique amalgamation (gluing) @s :: SCarrier (FObj p c)@ of a matching family over sieve @sTag@.
data Amalgamation (mTag :: Type) (sTag :: Type) (homC :: objC -> objC -> Type) (p :: Type) (c :: objC) where
    MkAmalgamation ::
        forall {objC} {mTag :: Type} {sTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {c :: objC}
               (s :: SCarrier (FObj p c)).
        Inspect s ->
        -- | Restriction of @s@ along every @f :: a -> c@ in @S@ equals the family's section at @f@.
        ( forall (a :: objC).
          (CatObj homC a) =>
          foreach (f :: homC a c) ->
          SieveMem sTag homC c a f ->
          EqS
            (FObj p a)
            (ApplySH (FMap p (OpCat homC) SetoidHom c a (MkOpCat f)) s)
            (MatchVal mTag homC p c a f)
        ) ->
        -- | Uniqueness: any other section @t@ with the same restrictions equals @s@.
        ( foreach (t :: SCarrier (FObj p c)) ->
          ( forall (a :: objC).
            (CatObj homC a) =>
            foreach (f :: homC a c) ->
            SieveMem sTag homC c a f ->
            EqS
                (FObj p a)
                (ApplySH (FMap p (OpCat homC) SetoidHom c a (MkOpCat f)) t)
                (MatchVal mTag homC p c a f)
          ) ->
          EqS (FObj p c) t s
        ) ->
        Amalgamation mTag sTag homC p c

-- | Proof that presheaf @p@ is separated for topology @jTag@ (at most one amalgamation).
data IsSeparated (jTag :: Type) (homC :: objC -> objC -> Type) (p :: Type) where
    MkIsSeparated ::
        forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type} {p :: Type}.
        (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom) =>
        ( forall (c :: objC) (sTag :: Type).
          (CatObj homC c) =>
          Sieve sTag homC c ->
          IsCovering jTag homC c sTag ->
          foreach (s1 :: SCarrier (FObj p c)) ->
          foreach (s2 :: SCarrier (FObj p c)) ->
          ( forall (a :: objC).
            (CatObj homC a) =>
            foreach (f :: homC a c) ->
            SieveMem sTag homC c a f ->
            EqS
                (FObj p a)
                (ApplySH (FMap p (OpCat homC) SetoidHom c a (MkOpCat f)) s1)
                (ApplySH (FMap p (OpCat homC) SetoidHom c a (MkOpCat f)) s2)
          ) ->
          EqS (FObj p c) s1 s2
        ) ->
        IsSeparated jTag homC p

-- | Proof that presheaf @p@ is a sheaf for topology @jTag@ (every matching family over a covering sieve has a unique amalgamation).
data IsSheaf (jTag :: Type) (homC :: objC -> objC -> Type) (p :: Type) where
    MkIsSheaf ::
        forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type} {p :: Type}.
        (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom) =>
        ( forall (c :: objC) (sTag :: Type) (mTag :: Type).
          (CatObj homC c) =>
          Sieve sTag homC c ->
          IsCovering jTag homC c sTag ->
          MatchingFamily mTag sTag homC p c ->
          Amalgamation mTag sTag homC p c
        ) ->
        IsSheaf jTag homC p

-- | Matching-family tag induced by restricting a global section @s :: SCarrier (FObj p c)@ along @S@.
data SectionMatchTag (homC :: objC -> objC -> Type) (p :: Type) (c :: objC) (s :: SCarrier (FObj p c))

type instance
    MatchVal (SectionMatchTag homC p c s) homC p c a f =
        ApplySH (FMap p (OpCat homC) SetoidHom c a (MkOpCat f)) s

-- | Every section @s :: SCarrier (FObj p c)@ induces a matching family over any sieve @S@ on @c@.
sectionMatchingFamily ::
    forall {objC} {sTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {c :: objC}.
    (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom, CatObj homC c) =>
    foreach (s :: SCarrier (FObj p c)) ->
    MatchingFamily (SectionMatchTag homC p c s) sTag homC p c
sectionMatchingFamily s =
    MkMatchingFamily
        ( \ @a f _ -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @c of
            Dict -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @a of
                Dict -> case fMapSpec @_ @_ @p @(OpCat homC) @SetoidHom (MkOpCat f) of
                    Reveal pf Refl -> applySHSpec pf s
        )
        ( \ @a f g eqFG _ _ -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @a of
            Dict -> case fMapCong @_ @_ @p @(OpCat homC) @SetoidHom (MkOpCat f) (MkOpCat g) (MkEqMor (MkOpCatEq eqFG)) of
                MkEqMor (MkSetoidHomEq eqPF) -> eqPF s
        )
        ( \ @_ @b f h _ _ -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @b of
            Dict -> case fMapComp @_ @_ @p @(OpCat homC) @SetoidHom (MkOpCat h) (MkOpCat f) of
                MkEqMor (MkSetoidHomEq eqComp) -> sSym @(FObj p b) (eqComp s)
        )

-- | Every sheaf is separated.
sheafIsSeparated ::
    forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type} {p :: Type}.
    IsSheaf jTag homC p ->
    IsSeparated jTag homC p
sheafIsSeparated (MkIsSheaf glue) =
    MkIsSeparated
        ( \ @c @sTag sSieve covS s1 s2 eqOnS ->
            case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @c of
                Dict -> case glue @c @sTag @(SectionMatchTag homC p c s1) sSieve covS (sectionMatchingFamily s1) of
                    MkAmalgamation _ _ uniq ->
                        uniq s1 (\ @a _ _ -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @a of Dict -> sRefl @(FObj p a))
                            ~==~ sSym @(FObj p c) (uniq s2 (\ @a f mem -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @a of Dict -> sSym @(FObj p a) (eqOnS f mem)))
        )

-- | Matching-family tag transported backward along a presheaf morphism @from :: PSh homC q p@.
data IsoMatchTag (homC :: objC -> objC -> Type) (p :: Type) (q :: Type) (from :: PSh homC q p) (mTag :: Type)

type instance
    MatchVal (IsoMatchTag homC p q from mTag) homC p c a f =
        EvalPShAct from a (MatchVal mTag homC q c a f)

transportMatchingFamily ::
    forall {objC} {sTag :: Type} {mTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {q :: Type} {c :: objC}.
    (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom, GenFunctor q (OpCat homC) SetoidHom, CatObj homC c) =>
    foreach (from :: PSh homC q p) ->
    MatchingFamily mTag sTag homC q c ->
    MatchingFamily (IsoMatchTag homC p q from mTag) sTag homC p c
transportMatchingFamily from (MkMatchingFamily mSpec mCong mCompat) =
    MkMatchingFamily
        ( \ @a f mem -> case mSpec f mem of
            Reveal x Refl -> evalPShActSpec @a from x
        )
        ( \ @a f g eqFG mf mg -> case mSpec f mf of
            Reveal xf Refl -> case mSpec g mg of
                Reveal xg Refl -> pshRespects @a from xf xg (mCong f g eqFG mf mg)
        )
        ( \ @a @b f h mf mfh -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @b of
            Dict -> case mSpec f mf of
                Reveal xf Refl -> case fMapSpec @_ @_ @q @(OpCat homC) @SetoidHom (MkOpCat h) of
                    Reveal qh Refl -> case fObjDict @_ @_ @q @(OpCat homC) @SetoidHom @a of
                        Dict -> case fObjDict @_ @_ @q @(OpCat homC) @SetoidHom @b of
                            Dict -> case applySHSpec qh xf of
                                Reveal qhXf Refl -> case compSpec @_ @homC f h of
                                    Reveal fh Refl -> case mSpec fh mfh of
                                        Reveal xfh Refl ->
                                            sSym @(FObj p b) (pshNaturality @a @b from (MkOpCat h) xf)
                                                ~==~ pshRespects @b from qhXf xfh (mCompat f h mf mfh)
        )

sheafIsoAmalgam ::
    forall {objC} {sTag :: Type} {mTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {q :: Type} {c :: objC}.
    (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom, GenFunctor q (OpCat homC) SetoidHom, CatObj homC c) =>
    foreach (to :: PSh homC p q) ->
    foreach (from :: PSh homC q p) ->
    IsGenCatIso (PSh homC) p q to from ->
    Amalgamation (IsoMatchTag homC p q from mTag) sTag homC p c ->
    MatchingFamily mTag sTag homC q c ->
    Amalgamation mTag sTag homC q c
sheafIsoAmalgam to from (MkIsGenCatIso _ (MkEqMor (MkPShEq rInv))) (MkAmalgamation (Reveal sP Refl) resP uniqP) (MkMatchingFamily mSpec _ _) =
    case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @c of
        Dict -> case fObjDict @_ @_ @q @(OpCat homC) @SetoidHom @c of
            Dict -> case evalPShActSpec @c to sP of
                Reveal sQ Refl ->
                    MkAmalgamation
                        (Reveal sQ Refl)
                        ( \ @a f mem -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @a of
                            Dict -> case fObjDict @_ @_ @q @(OpCat homC) @SetoidHom @a of
                                Dict -> case fMapSpec @_ @_ @p @(OpCat homC) @SetoidHom (MkOpCat f) of
                                    Reveal pf Refl -> case applySHSpec pf sP of
                                        Reveal pfSp Refl -> case mSpec f mem of
                                            Reveal xf Refl -> case evalPShActSpec @a from xf of
                                                Reveal fromXf Refl ->
                                                    sSym @(FObj q a) (pshNaturality @c @a to (MkOpCat f) sP)
                                                        ~==~ pshRespects @a to pfSp fromXf (resP f mem)
                                                        ~==~ rInv @a xf
                        )
                        ( \tQ resT -> case evalPShActSpec @c from tQ of
                            Reveal fromTQ Refl ->
                                sSym @(FObj q c) (rInv @c tQ)
                                    ~==~ pshRespects
                                        @c
                                        to
                                        fromTQ
                                        sP
                                        ( uniqP
                                            fromTQ
                                            ( \ @a f mem -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @a of
                                                Dict -> case fObjDict @_ @_ @q @(OpCat homC) @SetoidHom @a of
                                                    Dict -> case fMapSpec @_ @_ @q @(OpCat homC) @SetoidHom (MkOpCat f) of
                                                        Reveal qf Refl -> case applySHSpec qf tQ of
                                                            Reveal qfTq Refl -> case mSpec f mem of
                                                                Reveal xf Refl ->
                                                                    sSym @(FObj p a) (pshNaturality @c @a from (MkOpCat f) tQ)
                                                                        ~==~ pshRespects @a from qfTq xf (resT f mem)
                                            )
                                        )
                        )

-- | Being a sheaf is invariant under presheaf isomorphism.
sheafIsoPreserved ::
    forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {q :: Type}.
    (GenFunctor q (OpCat homC) SetoidHom) =>
    IsSheaf jTag homC p ->
    GenCatIso (PSh homC) p q ->
    IsSheaf jTag homC q
sheafIsoPreserved (MkIsSheaf glueP) (MkGenCatIso (Pair to (Pair from iso))) =
    MkIsSheaf
        ( \ @c @sTag @mTag sSieve covS mf ->
            sheafIsoAmalgam
                to
                from
                iso
                (glueP @c @sTag @(IsoMatchTag homC p q from mTag) sSieve covS (transportMatchingFamily from mf))
                mf
        )

-- ---------------------------------------------------------------------------
-- Category of sheaves Sh(C, J) and inclusion into PSh(C)
-- ---------------------------------------------------------------------------

-- | Class of presheaves @p@ equipped with a verified sheaf proof for topology @jTag@ on @homC@.
class (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom) => SheafObj (jTag :: Type) (homC :: objC -> objC -> Type) (p :: Type) where
    -- | Witness that presheaf @p@ is a sheaf for topology @jTag@.
    sheafProof :: IsSheaf jTag homC p

-- | Morphisms in the category of sheaves @Sh(C, J)@ (full subcategory of @PSh homC@).
data Sh (jTag :: Type) (homC :: objC -> objC -> Type) (p :: Type) (q :: Type) where
    MkSh ::
        forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {q :: Type}.
        PSh homC p q ->
        Sh jTag homC p q

-- | Unwrap a sheaf morphism to the underlying presheaf morphism.
type family UnSh (m :: Sh jTag homC p q) :: PSh homC p q where
    UnSh (MkSh alpha) = alpha

-- | Equivalence of sheaf morphisms inherited from @PSh homC@.
type ShEq ::
    forall {objC}.
    forall (jTag :: Type) ->
    forall (homC :: objC -> objC -> Type) ->
    forall (p :: Type) ->
    forall (q :: Type) ->
    Sh jTag homC p q -> Sh jTag homC p q -> Type
data ShEq jTag homC p q m1 m2 where
    MkShEq ::
        forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {q :: Type}
               {m1 :: Sh jTag homC p q} {m2 :: Sh jTag homC p q}.
        EqMor (PSh homC) p q (UnSh m1) (UnSh m2) ->
        ShEq jTag homC p q m1 m2

type instance CatObj (Sh jTag homC) p = SheafObj jTag homC p
type instance MorEq (Sh jTag homC) p q m1 m2 = ShEq jTag homC p q m1 m2
type instance IdMor (Sh jTag homC) p = MkSh PShId
type instance CompMor (Sh jTag homC) p q r m2 m1 = MkSh (PShComp (UnSh m2) (UnSh m1))

unShSpec ::
    forall {objC} {jTag :: Type} {homC :: objC -> objC -> Type} {p :: Type} {q :: Type}.
    foreach (m :: Sh jTag homC p q) ->
    some (a :: PSh homC p q) | m :~: MkSh a
unShSpec (MkSh a) = Pair a Refl

shCompCong ::
    forall {objC} (jTag :: Type) (homC :: objC -> objC -> Type) {p :: Type} {q :: Type} {r :: Type}.
    (PropagatesObj homC, SheafObj jTag homC p, SheafObj jTag homC q, SheafObj jTag homC r) =>
    foreach (g1 :: Sh jTag homC q r) ->
    foreach (g2 :: Sh jTag homC q r) ->
    foreach (f1 :: Sh jTag homC p q) ->
    foreach (f2 :: Sh jTag homC p q) ->
    EqMor (Sh jTag homC) q r g1 g2 ->
    EqMor (Sh jTag homC) p q f1 f2 ->
    EqMor (Sh jTag homC) p r (CompMor (Sh jTag homC) p q r g1 f1) (CompMor (Sh jTag homC) p q r g2 f2)
shCompCong g1 g2 f1 f2 (MkEqMor (MkShEq eqG)) (MkEqMor (MkShEq eqF)) =
    case unShSpec g1 of
        Pair g1' Refl -> case unShSpec g2 of
            Pair g2' Refl -> case unShSpec f1 of
                Pair f1' Refl -> case unShSpec f2 of
                    Pair f2' Refl -> MkEqMor (MkShEq (compCong g1' g2' f1' f2' eqG eqF))

instance (PropagatesObj homC) => GenCat (Sh jTag homC) where
    idSpec = Reveal (MkSh PShId) Refl
    compSpec (MkSh b) (MkSh a) = Reveal (MkSh (PShComp b a)) Refl
    eqRefl = MkEqMor (MkShEq eqRefl)
    eqSym (MkEqMor (MkShEq e)) = MkEqMor (MkShEq (eqSym e))
    eqTrans (MkEqMor (MkShEq e1)) (MkEqMor (MkShEq e2)) = MkEqMor (MkShEq (eqTrans e1 e2))
    compCong = shCompCong @jTag @homC
    idLeftE (MkSh a) = MkEqMor (MkShEq (idLeftE a))
    idRightE (MkSh a) = MkEqMor (MkShEq (idRightE a))
    compAssocE (MkSh c) (MkSh b) (MkSh a) = MkEqMor (MkShEq (compAssocE c b a))

-- | Full and faithful inclusion functor @Sh(C, J) -> PSh(C)@.
data SheafInclF (jTag :: Type) (homC :: objC -> objC -> Type)

type instance FObj (SheafInclF jTag homC) p = p
type instance FMap (SheafInclF jTag homC) (Sh jTag homC) (PSh homC) p q m = UnSh m
type instance FunctorExtra (SheafInclF jTag homC) (Sh jTag homC) (PSh homC) = PropagatesObj homC

instance (PropagatesObj homC) => GenFunctor (SheafInclF jTag homC) (Sh jTag homC) (PSh homC) where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec (MkSh a) = Reveal a Refl
    fMapCong _ _ (MkEqMor (MkShEq e)) = e
    fMapId = eqRefl
    fMapComp (MkSh _) (MkSh _) = eqRefl

-- | The sheaf inclusion functor @Sh(C, J) -> PSh(C)@ is full.
sheafInclFull ::
    forall {objC} (jTag :: Type) (homC :: objC -> objC -> Type).
    (PropagatesObj homC) =>
    IsFull (SheafInclF jTag homC) (Sh jTag homC) (PSh homC)
sheafInclFull =
    MkIsFull (\alpha -> MkFullPreimage (\k -> k (MkSh alpha) eqRefl))

-- | The sheaf inclusion functor @Sh(C, J) -> PSh(C)@ is faithful.
sheafInclFaithful ::
    forall {objC} (jTag :: Type) (homC :: objC -> objC -> Type).
    (PropagatesObj homC) =>
    IsFaithful (SheafInclF jTag homC) (Sh jTag homC) (PSh homC)
sheafInclFaithful =
    MkIsFaithful (\_ _ eq -> MkEqMor (MkShEq eq))

-- | The sheaf inclusion functor @Sh(C, J) -> PSh(C)@ is full and faithful.
sheafInclFullAndFaithful ::
    forall {objC} (jTag :: Type) (homC :: objC -> objC -> Type).
    (PropagatesObj homC) =>
    FullAndFaithful (SheafInclF jTag homC) (Sh jTag homC) (PSh homC)
sheafInclFullAndFaithful = MkFullAndFaithful (sheafInclFull @jTag @homC) (sheafInclFaithful @jTag @homC)

-- ---------------------------------------------------------------------------
-- Concrete verified sites and sheaf theorems
-- ---------------------------------------------------------------------------

-- | Tag for the trivial (indiscrete) Grothendieck topology where only maximal sieves cover.
data TrivialTop

type instance
    IsCovering TrivialTop homC c sTag =
        SieveSub MaximalSieve sTag homC c

-- | The trivial (indiscrete) Grothendieck topology on any setoid-enriched category.
trivialTopology ::
    forall {objC} (homC :: objC -> objC -> Type).
    (GenCat homC) =>
    GrothendieckTopology TrivialTop homC
trivialTopology =
    MkGrothendieckTopology
        sieveSubRefl
        (\g _ cov -> sieveSubTrans (MkSieveSub (\_ () -> ())) (pullbackSieveMono g cov))
        ( \ @c _ (MkSieve rCong _) (MkSieveSub maxInS) localCov ->
            case idSpec @_ @homC @c of
                Reveal idC Refl ->
                    case localCov idC (maxInS idC ()) of
                        MkSieveSub maxInIdR ->
                            MkSieveSub
                                ( \f () ->
                                    case compSpec @_ @homC idC f of
                                        Reveal idf Refl -> rCong idf f (idLeftE f) (maxInIdR f ())
                                )
        )
        (\(MkSieveEq sub12 _) cov1 -> sieveSubTrans cov1 sub12)

-- | The trivial site @(C, TrivialTop)@ on any category with object propagation.
trivialSite ::
    forall {objC} (homC :: objC -> objC -> Type).
    (PropagatesObj homC) =>
    Site TrivialTop homC
trivialSite = MkSite (trivialTopology @homC)

-- | Every presheaf on any category is a sheaf for the trivial topology 'TrivialTop'.
everyPresheafIsTrivialSheaf ::
    forall {objC} {homC :: objC -> objC -> Type} {p :: Type}.
    (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom) =>
    IsSheaf TrivialTop homC p
everyPresheafIsTrivialSheaf =
    MkIsSheaf
        ( \ @c @sTag @_ _ (MkSieveSub maxInS) (MkMatchingFamily mSpec mCong mCompat) ->
            case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @c of
                Dict -> case idSpec @_ @homC @c of
                    Reveal idC Refl ->
                        let memId :: SieveMem sTag homC c c idC
                            memId = maxInS idC ()
                         in case mSpec idC memId of
                                Reveal sec Refl ->
                                    MkAmalgamation
                                        (Reveal sec Refl)
                                        ( \ @a f memF -> case fObjDict @_ @_ @p @(OpCat homC) @SetoidHom @a of
                                            Dict -> case compSpec @_ @homC idC f of
                                                Reveal idf Refl ->
                                                    mCompat idC f memId (maxInS idf ())
                                                        ~==~ mCong idf f (idLeftE f) (maxInS idf ()) memF
                                        )
                                        ( \t resT -> case fMapId @_ @_ @p @(OpCat homC) @SetoidHom @c of
                                            MkEqMor (MkSetoidHomEq eqId) ->
                                                sSym @(FObj p c) (eqId t) ~==~ resT idC memId
                                        )
        )

-- | Every presheaf is automatically a 'SheafObj' for the trivial topology 'TrivialTop'.
instance (PropagatesObj homC, GenFunctor p (OpCat homC) SetoidHom) => SheafObj TrivialTop homC p where
    sheafProof = everyPresheafIsTrivialSheaf

-- | Witness that for morphism @g :: homC a c@, there is some @h :: homC b a@ with @g . h@ in sieve @sTag@.
data DenseWitness (sTag :: Type) (homC :: objC -> objC -> Type) (c :: objC) (a :: objC) (g :: homC a c) where
    MkDenseWitness ::
        forall {objC} {sTag :: Type} {homC :: objC -> objC -> Type} {c :: objC} {a :: objC} {g :: homC a c}
               (b :: objC) (h :: homC b a).
        (CatObj homC b) =>
        Inspect h ->
        SieveMem sTag homC c b (CompMor homC b a c g h) ->
        DenseWitness sTag homC c a g

-- | Tag for the dense (double-negation) Grothendieck topology on any category.
data DenseTop

-- | A sieve @sTag@ on @c@ is dense when every morphism into @c@ can be precomposed into @sTag@.
data DenseCovering (homC :: objC -> objC -> Type) (c :: objC) (sTag :: Type) where
    MkDenseCovering ::
        forall {objC} {homC :: objC -> objC -> Type} {c :: objC} {sTag :: Type}.
        ( forall (a :: objC).
          (CatObj homC a) =>
          foreach (g :: homC a c) ->
          DenseWitness sTag homC c a g
        ) ->
        DenseCovering homC c sTag

type instance IsCovering DenseTop homC c sTag = DenseCovering homC c sTag

-- | The dense (double-negation) Grothendieck topology on any setoid-enriched category.
denseTopology ::
    forall {objC} (homC :: objC -> objC -> Type).
    (GenCat homC) =>
    GrothendieckTopology DenseTop homC
denseTopology =
    MkGrothendieckTopology
        ( MkDenseCovering
            ( \ @a _ -> case idSpec @_ @homC @a of
                Reveal idA Refl -> MkDenseWitness (Reveal idA Refl) ()
            )
        )
        ( \g (MkSieve sCong _) (MkDenseCovering denseS) ->
            MkDenseCovering
                ( \f -> case compSpec @_ @homC g f of
                    Reveal gf Refl -> case denseS gf of
                        MkDenseWitness (Reveal h Refl) memGfh ->
                            case compSpec @_ @homC gf h of
                                Reveal gfh Refl -> case compSpec @_ @homC f h of
                                    Reveal fh Refl -> case compSpec @_ @homC g fh of
                                        Reveal g_fh Refl ->
                                            MkDenseWitness (Reveal h Refl) (sCong gfh g_fh (compAssocE g f h) memGfh)
                )
        )
        ( \_ (MkSieve rCong _) (MkDenseCovering denseS) localR ->
            MkDenseCovering
                ( \g -> case denseS g of
                    MkDenseWitness (Reveal h1 Refl) memGh1 ->
                        case compSpec @_ @homC g h1 of
                            Reveal gh1 Refl -> case localR gh1 memGh1 of
                                MkDenseCovering denseR -> case idSpec @_ @homC of
                                    Reveal idB Refl -> case denseR idB of
                                        MkDenseWitness (Reveal h2 Refl) memIdH2 ->
                                            case compSpec @_ @homC idB h2 of
                                                Reveal idh2 Refl -> case compSpec @_ @homC gh1 idh2 of
                                                    Reveal lhs Refl -> case compSpec @_ @homC h1 h2 of
                                                        Reveal h1h2 Refl -> case compSpec @_ @homC g h1h2 of
                                                            Reveal rhs Refl ->
                                                                case compSpec @_ @homC gh1 h2 of
                                                                    Reveal _ Refl ->
                                                                        MkDenseWitness
                                                                            (Reveal h1h2 Refl)
                                                                            ( rCong
                                                                                lhs
                                                                                rhs
                                                                                (compCongR gh1 idh2 h2 (idLeftE h2) ~== compAssocE g h1 h2)
                                                                                memIdH2
                                                                            )
                )
        )
        ( \(MkSieveEq (MkSieveSub sub12) _) (MkDenseCovering dense1) ->
            MkDenseCovering
                ( \g -> case dense1 g of
                    MkDenseWitness (Reveal h Refl) mem -> case compSpec @_ @homC g h of
                        Reveal gh Refl -> MkDenseWitness (Reveal h Refl) (sub12 gh mem)
                )
        )

-- | The dense (double-negation) site @(C, DenseTop)@ on any category with object propagation.
denseSite ::
    forall {objC} (homC :: objC -> objC -> Type).
    (PropagatesObj homC) =>
    Site DenseTop homC
denseSite = MkSite (denseTopology @homC)

-- | Tag for the Alexandrov topology on the Peano preorder @PreorderMor LE@ where a sieve on @n@ covers iff @PreId@ belongs to it.
data AlexandrovTop

type instance
    IsCovering AlexandrovTop (PreorderMor LE) n sTag =
        SieveMem sTag (PreorderMor LE) n n PreId

-- | The Alexandrov Grothendieck topology on the Peano preorder category @PreorderMor LE@.
alexandrovTopology :: GrothendieckTopology AlexandrovTop (PreorderMor LE)
alexandrovTopology =
    MkGrothendieckTopology
        ()
        ( \ @c @d g (MkSieve sCong sClosed) memId ->
            case idSpec @_ @(PreorderMor LE) @c of
                Reveal idC Refl -> case idSpec @_ @(PreorderMor LE) @d of
                    Reveal idD Refl -> case compSpec @_ @(PreorderMor LE) idC g of
                        Reveal idG Refl -> case compSpec @_ @(PreorderMor LE) g idD of
                            Reveal gId Refl ->
                                sCong idG gId (idLeftE g ~== eqSym (idRightE g)) (sClosed idC g memId)
        )
        ( \ @c _ (MkSieve rCong _) memIdS localR ->
            case idSpec @_ @(PreorderMor LE) @c of
                Reveal idC Refl -> case compSpec @_ @(PreorderMor LE) idC idC of
                    Reveal idId Refl ->
                        rCong idId idC (idLeftE idC) (localR idC memIdS)
        )
        (\ @c (MkSieveEq (MkSieveSub sub12) _) memId -> case idSpec @_ @(PreorderMor LE) @c of Reveal idC Refl -> sub12 idC memId)

-- | The Alexandrov site @(PreorderMor LE, AlexandrovTop)@.
alexandrovSite :: Site AlexandrovTop (PreorderMor LE)
alexandrovSite = MkSite alexandrovTopology

-- | Every presheaf on @PreorderMor LE@ is a sheaf for 'AlexandrovTop' (since @PreId@ is in every covering sieve).
everyPresheafIsAlexandrovSheaf ::
    forall {p :: Type}.
    (GenFunctor p (OpCat (PreorderMor LE)) SetoidHom) =>
    IsSheaf AlexandrovTop (PreorderMor LE) p
everyPresheafIsAlexandrovSheaf =
    MkIsSheaf
        ( \ @c @sTag @_ (MkSieve sCong _) memId (MkMatchingFamily mSpec mCong mCompat) ->
            case fObjDict @_ @_ @p @(OpCat (PreorderMor LE)) @SetoidHom @c of
                Dict -> case idSpec @_ @(PreorderMor LE) @c of
                    Reveal idC Refl -> case mSpec idC memId of
                        Reveal sec Refl ->
                            MkAmalgamation
                                (Reveal sec Refl)
                                ( \ @a f memF -> case fObjDict @_ @_ @p @(OpCat (PreorderMor LE)) @SetoidHom @a of
                                    Dict -> case compSpec @_ @(PreorderMor LE) idC f of
                                        Reveal idf Refl ->
                                            let memIdf :: SieveMem sTag (PreorderMor LE) c a idf
                                                memIdf = sCong f idf (eqSym (idLeftE f)) memF
                                             in mCompat idC f memId memIdf ~==~ mCong idf f (idLeftE f) memIdf memF
                                )
                                ( \t resT -> case fMapId @_ @_ @p @(OpCat (PreorderMor LE)) @SetoidHom @c of
                                    MkEqMor (MkSetoidHomEq eqId) ->
                                        sSym @(FObj p c) (eqId t) ~==~ resT idC memId
                                )
        )
