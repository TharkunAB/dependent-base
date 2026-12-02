{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Abstract Rewriting Systems (ARS): reflexive-transitive closure ('Star'),
convertible closure ('Conv'), joinability ('Join'), deterministic normal-form
uniqueness, the Takahashi complete-development confluence chain, parallel
sandwich confluence, and 0-or-1-step weak simulation lifting.
-}
module Data.Relation.Rewriting.Dependent (
    -- * Reflexive-transitive closure
    Star (..),
    starSingle,
    starTrans,
    starSnoc,
    starMap,
    starMapR,
    starIdem,
    starImage,
    starMap2,
    starAll2,
    starAll2With,

    -- * Normal forms and deterministic reduction
    NormalForm,
    Deterministic,
    detStarPrefix,
    detStarToNF,

    -- * Joinability and convertible closure
    Join (..),
    joinRefl,
    joinSym,
    joinStepL,
    joinStepR,
    joinStarL,
    joinStarR,
    joinMap,
    joinMapR,
    joinImage,
    joinMap2,
    joinAll2,
    joinAll2With,
    Conv (..),
    convSym,
    convTrans,
    starToConv,
    joinToConv,

    -- * Takahashi confluence chain (erased endpoints)
    Join1 (..),
    StripJoin (..),
    Triangle,
    Diamond,
    Strip,
    Confluent,
    triangleToDiamond,
    diamondToStrip,
    stripToConfluent,
    diamondToConfluent,
    triangleToConfluent,
    confluentToChurchRosser,
    joinTrans,
    confluentUniqueNF,
    sandwichedConfluent,

    -- * Takahashi confluence chain (retained endpoints)
    StepTarget,
    StepSource,
    TriangleR,
    DiamondR,
    StripR,
    ConfluentR,
    triangleToDiamondR,
    diamondToStripR,
    stripToConfluentR,
    diamondToConfluentR,
    triangleToConfluentR,
    joinTransR,
    confluentToChurchRosserR,
    confluentUniqueNFR,
    sandwichedConfluentR,

    -- * 0-or-1-step weak simulation lifting
    OptStep (..),
    optToStar,
    simWeakToStar,
) where

import Data.Decision (Not, absurd)
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..))
import Data.Type.Equality.Dependent (Inspect (..), Matchability, U, (:~:) (Refl))
import Prelude ()

-- | Reflexive-transitive closure of a binary reduction relation @r@.
data Star (r :: a -> a -> Type) (x :: a) (y :: a) where
    StarRefl :: forall {a} {r :: a -> a -> Type} {x :: a}. Star r x x
    StarStep ::
        forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
        r x y ->
        Star r y z ->
        Star r x z

-- | Lift a single @r@-step into 'Star'.
starSingle :: forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}. r x y -> Star r x y
starSingle step = StarStep step StarRefl

-- | Transitivity of 'Star'.
starTrans ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    Star r x y ->
    Star r y z ->
    Star r x z
starTrans StarRefl yz = yz
starTrans (StarStep xy rest) yz = StarStep xy (starTrans rest yz)

-- | Append a single step at the end of a 'Star' derivation.
starSnoc ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    Star r x y ->
    r y z ->
    Star r x z
starSnoc xy yz = starTrans xy (starSingle yz)

-- | Map a relation inclusion over a 'Star' derivation.
starMap ::
    forall {a} {r :: a -> a -> Type} {s :: a -> a -> Type} {x :: a} {y :: a}.
    (forall {u :: a} {v :: a}. r u v -> s u v) ->
    Star r x y ->
    Star s x y
starMap _ StarRefl = StarRefl
starMap f (StarStep xy rest) = StarStep (f xy) (starMap f rest)

-- | Map a retained-endpoint relation inclusion over a 'Star' derivation using a target-recovery callback.
starMapR ::
    forall {a} {r :: a -> a -> Type} {s :: a -> a -> Type} {y :: a}.
    StepTarget r ->
    (forall {v :: a}. foreach (u :: a) -> r u v -> s u v) ->
    foreach (x :: a) ->
    Star r x y ->
    Star s x y
starMapR _ _ _ StarRefl = StarRefl
starMapR target f x (StarStep xy rest) =
    case target x xy of
        Reveal x1 Refl -> StarStep (f x xy) (starMapR target f x1 rest)

-- | Idempotence of reflexive-transitive closure.
starIdem ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}.
    Star (Star r) x y ->
    Star r x y
starIdem StarRefl = StarRefl
starIdem (StarStep xy rest) = starTrans xy (starIdem rest)

-- | Lift a step simulation along @f@ to multi-step 'Star' derivations.
starImage ::
    forall {a} {b} {m :: Matchability} {r :: a -> a -> Type} {s :: b -> b -> Type} (f :: a %m -> b) {x :: a} {y :: a}.
    (forall {u :: a} {v :: a}. r u v -> s (f u) (f v)) ->
    Star r x y ->
    Star s (f x) (f y)
starImage _ StarRefl = StarRefl
starImage sim (StarStep xy rest) = StarStep (sim xy) (starImage @f sim rest)

-- | Lift two multi-step 'Star' derivations through a binary constructor or function @f@.
starMap2 ::
    forall
        {a}
        {b}
        {c}
        {m1 :: Matchability}
        {m2 :: Matchability}
        {r1 :: a -> a -> Type}
        {r2 :: b -> b -> Type}
        {s :: c -> c -> Type}
        (f :: a %m1 -> b %m2 -> c)
        {x1 :: a}
        {y1 :: a}
        {x2 :: b}
        {y2 :: b}.
    (forall {u :: a} {v :: a}. r1 u v -> s (f u x2) (f v x2)) ->
    (forall {u :: b} {v :: b}. r2 u v -> s (f y1 u) (f y1 v)) ->
    Star r1 x1 y1 ->
    Star r2 x2 y2 ->
    Star s (f x1 x2) (f y1 y2)
starMap2 stepL stepR xy1 xy2 = starTrans (goL xy1) (goR xy2)
  where
    goL :: forall {u :: a} {v :: a}. Star r1 u v -> Star s (f u x2) (f v x2)
    goL StarRefl = StarRefl
    goL (StarStep step rest) = StarStep (stepL step) (goL rest)

    goR :: forall {u :: b} {v :: b}. Star r2 u v -> Star s (f y1 u) (f y1 v)
    goR StarRefl = StarRefl
    goR (StarStep step rest) = StarStep (stepR step) (goR rest)

all2ReflFromL ::
    forall {a} {b} {p :: a -> b -> Type} {r :: a -> a -> Type} {xs :: [a]} {ys :: [b]}.
    (forall {u :: a}. r u u) ->
    All2 p xs ys ->
    All2 r xs xs
all2ReflFromL _ ANil2 = ANil2
all2ReflFromL reflR (ACons2 _ rest) = ACons2 reflR (all2ReflFromL reflR rest)

all2ReflFromR ::
    forall {a} {b} {p :: a -> b -> Type} {r :: b -> b -> Type} {xs :: [a]} {ys :: [b]}.
    (forall {u :: b}. r u u) ->
    All2 p xs ys ->
    All2 r ys ys
all2ReflFromR _ ANil2 = ANil2
all2ReflFromR reflR (ACons2 _ rest) = ACons2 reflR (all2ReflFromR reflR rest)

liftAll2Head ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {zs :: [a]}.
    Star r x y ->
    All2 r zs zs ->
    Star (All2 r) (x : zs) (y : zs)
liftAll2Head StarRefl _ = StarRefl
liftAll2Head (StarStep step more) reflZs =
    StarStep (ACons2 step reflZs) (liftAll2Head more reflZs)

liftAll2Tail ::
    forall {a} {r :: a -> a -> Type} {y :: a} {xs :: [a]} {ys :: [a]}.
    (forall {u :: a}. r u u) ->
    Star (All2 r) xs ys ->
    Star (All2 r) (y : xs) (y : ys)
liftAll2Tail _ StarRefl = StarRefl
liftAll2Tail reflR (StarStep step more) =
    StarStep (ACons2 reflR step) (liftAll2Tail reflR more)

-- | Lift elementwise multi-step derivations into @Star (All2 r)@ for a reflexive relation @r@.
starAll2 ::
    forall {a} {r :: a -> a -> Type} {xs :: [a]} {ys :: [a]}.
    (forall {u :: a}. r u u) ->
    All2 (Star r) xs ys ->
    Star (All2 r) xs ys
starAll2 _ ANil2 = StarRefl
starAll2 reflR (ACons2 xy rest) =
    starTrans
        (liftAll2Head xy (all2ReflFromL reflR rest))
        (liftAll2Tail reflR (starAll2 reflR rest))

-- | Lift elementwise multi-step derivations into any list-congruent relation @s@.
starAll2With ::
    forall {a} {r :: a -> a -> Type} {s :: [a] -> [a] -> Type} {xs :: [a]} {ys :: [a]}.
    (forall {u :: a} {v :: a} {ws :: [a]}. r u v -> s (u : ws) (v : ws)) ->
    (forall {w :: a} {us :: [a]} {vs :: [a]}. s us vs -> s (w : us) (w : vs)) ->
    All2 (Star r) xs ys ->
    Star s xs ys
starAll2With _ _ ANil2 = StarRefl
starAll2With stepH stepT (ACons2 xy rest) =
    starMap2 @(:) stepH stepT xy (starAll2With stepH stepT rest)

-- | Proof that @x@ has no outgoing @r@-step.
type NormalForm (r :: a -> a -> Type) (x :: a) = forall {y :: a}. Not (r x y)

-- | Proof that every term takes at most one @r@-step.
type Deterministic (r :: a -> a -> Type) =
    forall {x :: a} {y :: a} {z :: a}. r x y -> r x z -> y :~: z

-- | Under a deterministic relation, any multi-step prefix continues to the same normal form.
detStarPrefix ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    Deterministic r ->
    Star r x y ->
    Star r x z ->
    NormalForm r z ->
    Star r y z
detStarPrefix _ StarRefl xz _ = xz
detStarPrefix _ (StarStep xy _) StarRefl nfZ = absurd (nfZ xy)
detStarPrefix det (StarStep xy1 restY) (StarStep xz1 restZ) nfZ =
    case det xy1 xz1 of
        Refl -> detStarPrefix det restY restZ nfZ

-- | Under a deterministic relation, any two normal forms reachable from @x@ are equal.
detStarToNF ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    Deterministic r ->
    Star r x y ->
    Star r x z ->
    NormalForm r y ->
    NormalForm r z ->
    y :~: z
detStarToNF det xy xz nfY nfZ = case detStarPrefix det xy xz nfZ of
    StarRefl -> Refl
    StarStep step _ -> absurd (nfY step)

-- | Common-reduct witness that @x@ and @y@ are joinable under @Star r@.
data Join (r :: a -> a -> Type) (x :: a) (y :: a) where
    MkJoin ::
        forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
        Star r x z ->
        Star r y z ->
        Join r x y

-- | Reflexivity of joinability.
joinRefl :: forall {a} {r :: a -> a -> Type} {x :: a}. Join r x x
joinRefl = MkJoin StarRefl StarRefl

-- | Symmetry of joinability.
joinSym :: forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}. Join r x y -> Join r y x
joinSym (MkJoin xz yz) = MkJoin yz xz

-- | Prepend an @r@-step to the left side of a 'Join' witness.
joinStepL ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    r x y ->
    Join r y z ->
    Join r x z
joinStepL xy (MkJoin yw zw) = MkJoin (StarStep xy yw) zw

-- | Prepend an @r@-step to the right side of a 'Join' witness.
joinStepR ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    r y z ->
    Join r x z ->
    Join r x y
joinStepR yz (MkJoin xw zw) = MkJoin xw (StarStep yz zw)

-- | Prepend a multi-step 'Star' derivation to the left side of a 'Join' witness.
joinStarL ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    Star r x y ->
    Join r y z ->
    Join r x z
joinStarL xy (MkJoin yw zw) = MkJoin (starTrans xy yw) zw

-- | Prepend a multi-step 'Star' derivation to the right side of a 'Join' witness.
joinStarR ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    Star r y z ->
    Join r x z ->
    Join r x y
joinStarR yz (MkJoin xw zw) = MkJoin xw (starTrans yz zw)

-- | Map a relation inclusion over both sides of a 'Join' witness.
joinMap ::
    forall {a} {r :: a -> a -> Type} {s :: a -> a -> Type} {x :: a} {y :: a}.
    (forall {u :: a} {v :: a}. r u v -> s u v) ->
    Join r x y ->
    Join s x y
joinMap f (MkJoin xz yz) = MkJoin (starMap f xz) (starMap f yz)

-- | Map a retained-endpoint relation inclusion over both sides of a 'Join' witness.
joinMapR ::
    forall {a} {r :: a -> a -> Type} {s :: a -> a -> Type}.
    StepTarget r ->
    (forall {v :: a}. foreach (u :: a) -> r u v -> s u v) ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    Join r x y ->
    Join s x y
joinMapR target f x y (MkJoin xz yz) =
    MkJoin (starMapR target f x xz) (starMapR target f y yz)

-- | Lift a 'Join' witness along @f@ using a single-step simulation.
joinImage ::
    forall {a} {b} {m :: Matchability} {r :: a -> a -> Type} {s :: b -> b -> Type} (f :: a %m -> b) {x :: a} {y :: a}.
    (forall {u :: a} {v :: a}. r u v -> s (f u) (f v)) ->
    Join r x y ->
    Join s (f x) (f y)
joinImage sim (MkJoin xz yz) = MkJoin (starImage @f sim xz) (starImage @f sim yz)

-- | Lift two 'Join' witnesses through a matchable binary constructor @f@.
joinMap2 ::
    forall
        {a}
        {b}
        {c}
        {r1 :: a -> a -> Type}
        {r2 :: b -> b -> Type}
        {s :: c -> c -> Type}
        (f :: a -> b -> c)
        {x1 :: a}
        {y1 :: a}
        {x2 :: b}
        {y2 :: b}.
    (forall {u :: a} {v :: a} {w :: b}. r1 u v -> s (f u w) (f v w)) ->
    (forall {w :: a} {u :: b} {v :: b}. r2 u v -> s (f w u) (f w v)) ->
    Join r1 x1 y1 ->
    Join r2 x2 y2 ->
    Join s (f x1 x2) (f y1 y2)
joinMap2 stepL stepR (MkJoin x1z1 y1z1) (MkJoin x2z2 y2z2) =
    MkJoin
        (starMap2 @f stepL stepR x1z1 x2z2)
        (starMap2 @f stepL stepR y1z1 y2z2)

-- | Lift elementwise 'Join' witnesses into @Join (All2 r)@ for a reflexive relation @r@.
joinAll2 ::
    forall {a} {r :: a -> a -> Type} {xs :: [a]} {ys :: [a]}.
    (forall {u :: a}. r u u) ->
    All2 (Join r) xs ys ->
    Join (All2 r) xs ys
joinAll2 _ ANil2 = MkJoin StarRefl StarRefl
joinAll2 reflR (ACons2 (MkJoin xz yz) rest) =
    case joinAll2 reflR rest of
        MkJoin xszs yszs ->
            MkJoin
                (starTrans (liftAll2Head xz (all2ReflFromL reflR rest)) (liftAll2Tail reflR xszs))
                (starTrans (liftAll2Head yz (all2ReflFromR reflR rest)) (liftAll2Tail reflR yszs))

-- | Lift elementwise 'Join' witnesses into any list-congruent relation @s@.
joinAll2With ::
    forall {a} {r :: a -> a -> Type} {s :: [a] -> [a] -> Type} {xs :: [a]} {ys :: [a]}.
    (forall {u :: a} {v :: a} {ws :: [a]}. r u v -> s (u : ws) (v : ws)) ->
    (forall {w :: a} {us :: [a]} {vs :: [a]}. s us vs -> s (w : us) (w : vs)) ->
    All2 (Join r) xs ys ->
    Join s xs ys
joinAll2With _ _ ANil2 = MkJoin StarRefl StarRefl
joinAll2With stepH stepT (ACons2 j rest) =
    joinMap2 @(:) stepH stepT j (joinAll2With stepH stepT rest)

-- | Symmetric-reflexive-transitive (convertibility) closure of @r@.
data Conv (r :: a -> a -> Type) (x :: a) (y :: a) where
    ConvRefl :: forall {a} {r :: a -> a -> Type} {x :: a}. Conv r x x
    ConvFwd ::
        forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
        r x y ->
        Conv r y z ->
        Conv r x z
    ConvBwd ::
        forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
        r y x ->
        Conv r y z ->
        Conv r x z

-- | Transitivity of convertibility 'Conv'.
convTrans ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    Conv r x y ->
    Conv r y z ->
    Conv r x z
convTrans ConvRefl yz = yz
convTrans (ConvFwd xy rest) yz = ConvFwd xy (convTrans rest yz)
convTrans (ConvBwd yx rest) yz = ConvBwd yx (convTrans rest yz)

-- | Symmetry of convertibility 'Conv'.
convSym :: forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}. Conv r x y -> Conv r y x
convSym ConvRefl = ConvRefl
convSym (ConvFwd xy rest) = convTrans (convSym rest) (ConvBwd xy ConvRefl)
convSym (ConvBwd yx rest) = convTrans (convSym rest) (ConvFwd yx ConvRefl)

-- | Embed a multi-step reduction into convertibility 'Conv'.
starToConv :: forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}. Star r x y -> Conv r x y
starToConv StarRefl = ConvRefl
starToConv (StarStep xy rest) = ConvFwd xy (starToConv rest)

-- | Embed joinability into convertibility 'Conv'.
joinToConv :: forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}. Join r x y -> Conv r x y
joinToConv (MkJoin xz yz) = convTrans (starToConv xz) (convSym (starToConv yz))

-- | One-step diamond witness closing a single-step peak.
data Join1 (r :: a -> a -> Type) (y :: a) (z :: a) where
    MkJoin1 ::
        forall {a} {r :: a -> a -> Type} {y :: a} {z :: a} {w :: a}.
        r y w ->
        r z w ->
        Join1 r y z

-- | Strip-lemma witness closing one step against a multi-step derivation.
data StripJoin (r :: a -> a -> Type) (y :: a) (z :: a) where
    MkStripJoin ::
        forall {a} {r :: a -> a -> Type} {y :: a} {z :: a} {w :: a}.
        Star r y w ->
        r z w ->
        StripJoin r y z

-- | Takahashi triangle property for complete development @dev@.
type Triangle (r :: a -> a -> Type) (dev :: a %U -> a) =
    forall {x :: a} {y :: a}. r x y -> r y (dev x)

-- | Single-step diamond property for @r@.
type Diamond (r :: a -> a -> Type) =
    forall {x :: a} {y :: a} {z :: a}. r x y -> r x z -> Join1 r y z

-- | Strip property for @r@.
type Strip (r :: a -> a -> Type) =
    forall {x :: a} {y :: a} {z :: a}. r x y -> Star r x z -> StripJoin r y z

-- | Confluence of @r@: every multi-step peak is joinable.
type Confluent (r :: a -> a -> Type) =
    forall {x :: a} {y :: a} {z :: a}. Star r x y -> Star r x z -> Join r y z

-- | Takahashi's lemma: the triangle property implies the diamond property.
triangleToDiamond ::
    forall {a} {r :: a -> a -> Type} (dev :: a %U -> a).
    Triangle r dev ->
    Diamond r
triangleToDiamond tri xy xz = MkJoin1 (tri xy) (tri xz)

-- | The diamond property implies the strip lemma.
diamondToStrip :: forall {a} {r :: a -> a -> Type}. Diamond r -> Strip r
diamondToStrip _ xy StarRefl = MkStripJoin StarRefl xy
diamondToStrip diam xy (StarStep xz1 rest) =
    case diam xy xz1 of
        MkJoin1 yw z1w ->
            case diamondToStrip diam z1w rest of
                MkStripJoin wu zw -> MkStripJoin (StarStep yw wu) zw

-- | The strip lemma implies confluence.
stripToConfluent :: forall {a} {r :: a -> a -> Type}. Strip r -> Confluent r
stripToConfluent _ StarRefl xz = MkJoin xz StarRefl
stripToConfluent strip (StarStep xy1 restY) xz =
    case strip xy1 xz of
        MkStripJoin y1w zw ->
            case stripToConfluent strip restY y1w of
                MkJoin yu wu -> MkJoin yu (StarStep zw wu)

-- | The diamond property implies confluence.
diamondToConfluent :: forall {a} {r :: a -> a -> Type}. Diamond r -> Confluent r
diamondToConfluent diam = stripToConfluent (diamondToStrip diam)

-- | The Takahashi triangle property implies confluence.
triangleToConfluent ::
    forall {a} {r :: a -> a -> Type} (dev :: a %U -> a).
    Triangle r dev ->
    Confluent r
triangleToConfluent tri = diamondToConfluent (triangleToDiamond @dev tri)

-- | Confluence implies transitivity of joinability.
joinTrans ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a} {z :: a}.
    Confluent r ->
    Join r x y ->
    Join r y z ->
    Join r x z
joinTrans conf (MkJoin xu yu) (MkJoin yv zv) =
    case conf yu yv of
        MkJoin uw vw -> MkJoin (starTrans xu uw) (starTrans zv vw)

-- | Church-Rosser theorem: under a confluent relation, convertible terms are joinable.
confluentToChurchRosser ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}.
    Confluent r ->
    Conv r x y ->
    Join r x y
confluentToChurchRosser _ ConvRefl = joinRefl
confluentToChurchRosser conf (ConvFwd xy rest) =
    joinStepL xy (confluentToChurchRosser conf rest)
confluentToChurchRosser conf (ConvBwd yx rest) =
    joinTrans conf (MkJoin StarRefl (starSingle yx)) (confluentToChurchRosser conf rest)

-- | Under a confluent relation, any two convertible normal forms are equal.
confluentUniqueNF ::
    forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}.
    Confluent r ->
    Conv r x y ->
    NormalForm r x ->
    NormalForm r y ->
    x :~: y
confluentUniqueNF conf conv nfX nfY =
    case confluentToChurchRosser conf conv of
        MkJoin StarRefl StarRefl -> Refl
        MkJoin (StarStep step _) _ -> absurd (nfX step)
        MkJoin StarRefl (StarStep step _) -> absurd (nfY step)

{- | Sandwich lemma: if @r@ is contained in a confluent relation @p@ whose steps
embed into @Star r@, then @r@ is confluent.
-}
sandwichedConfluent ::
    forall {a} {r :: a -> a -> Type} {p :: a -> a -> Type}.
    (forall {u :: a} {v :: a}. r u v -> p u v) ->
    (forall {u :: a} {v :: a}. p u v -> Star r u v) ->
    Confluent p ->
    Confluent r
sandwichedConfluent toP fromP confP xy xz =
    case confP (starMap toP xy) (starMap toP xz) of
        MkJoin yw zw -> MkJoin (starIdem (starMap fromP yw)) (starIdem (starMap fromP zw))

-- | Target-recovery callback producing a runtime retained witness for the right endpoint of @r x y@.
type StepTarget (r :: a -> a -> Type) =
    forall {y :: a}. foreach (x :: a) -> r x y -> Inspect y

-- | Source-recovery callback producing a runtime retained witness for the left endpoint of @r y x@.
type StepSource (r :: a -> a -> Type) =
    forall {y :: a}. foreach (x :: a) -> r y x -> Inspect y

-- | Retained-endpoint Takahashi triangle property for complete development @dev@.
type TriangleR (r :: a -> a -> Type) (dev :: a %U -> a) =
    forall {y :: a}. foreach (x :: a) -> r x y -> r y (dev x)

-- | Retained-endpoint single-step diamond property for @r@.
type DiamondR (r :: a -> a -> Type) =
    forall {y :: a} {z :: a}. foreach (x :: a) -> r x y -> r x z -> Join1 r y z

-- | Retained-endpoint strip property for @r@.
type StripR (r :: a -> a -> Type) =
    forall {y :: a} {z :: a}. foreach (x :: a) -> r x y -> Star r x z -> StripJoin r y z

-- | Retained-endpoint confluence of @r@: every multi-step peak from retained @x@ is joinable.
type ConfluentR (r :: a -> a -> Type) =
    forall {y :: a} {z :: a}. foreach (x :: a) -> Star r x y -> Star r x z -> Join r y z

-- | Retained-endpoint Takahashi lemma: 'TriangleR' implies 'DiamondR'.
triangleToDiamondR ::
    forall {a} {r :: a -> a -> Type} (dev :: a %U -> a).
    TriangleR r dev ->
    DiamondR r
triangleToDiamondR tri x xy xz = MkJoin1 (tri x xy) (tri x xz)

-- | Retained-endpoint strip lemma from 'DiamondR' and a target-recovery callback.
diamondToStripR ::
    forall {a} {r :: a -> a -> Type}.
    StepTarget r ->
    DiamondR r ->
    StripR r
diamondToStripR target diam x xy xz = case xz of
    StarRefl -> MkStripJoin StarRefl xy
    StarStep xz1 rest ->
        case diam x xy xz1 of
            MkJoin1 yw z1w ->
                case target x xz1 of
                    Reveal z1 Refl ->
                        case diamondToStripR target diam z1 z1w rest of
                            MkStripJoin wu zw -> MkStripJoin (StarStep yw wu) zw

-- | Retained-endpoint confluence from 'StripR' and a target-recovery callback.
stripToConfluentR ::
    forall {a} {r :: a -> a -> Type}.
    StepTarget r ->
    StripR r ->
    ConfluentR r
stripToConfluentR target strip x xy xz = case xy of
    StarRefl -> MkJoin xz StarRefl
    StarStep xy1 restY ->
        case strip x xy1 xz of
            MkStripJoin y1w zw ->
                case target x xy1 of
                    Reveal y1 Refl ->
                        case stripToConfluentR target strip y1 restY y1w of
                            MkJoin yu wu -> MkJoin yu (StarStep zw wu)

-- | Retained-endpoint diamond implies retained-endpoint confluence.
diamondToConfluentR ::
    forall {a} {r :: a -> a -> Type}.
    StepTarget r ->
    DiamondR r ->
    ConfluentR r
diamondToConfluentR target diam = stripToConfluentR target (diamondToStripR target diam)

-- | Retained-endpoint Takahashi triangle implies retained-endpoint confluence.
triangleToConfluentR ::
    forall {a} {r :: a -> a -> Type} (dev :: a %U -> a).
    StepTarget r ->
    TriangleR r dev ->
    ConfluentR r
triangleToConfluentR target tri = diamondToConfluentR target (triangleToDiamondR @dev tri)

-- | Retained-endpoint confluence implies transitivity of joinability through retained midpoint @y@.
joinTransR ::
    forall {a} {r :: a -> a -> Type} {x :: a} {z :: a}.
    ConfluentR r ->
    foreach (y :: a) ->
    Join r x y ->
    Join r y z ->
    Join r x z
joinTransR conf y (MkJoin xu yu) (MkJoin yv zv) =
    case conf y yu yv of
        MkJoin uw vw -> MkJoin (starTrans xu uw) (starTrans zv vw)

-- | Retained-endpoint Church-Rosser theorem from 'ConfluentR' and step endpoint recovery.
confluentToChurchRosserR ::
    forall {a} {r :: a -> a -> Type} {y :: a}.
    StepTarget r ->
    StepSource r ->
    ConfluentR r ->
    foreach (x :: a) ->
    Conv r x y ->
    Join r x y
confluentToChurchRosserR target source conf x conv = case conv of
    ConvRefl -> joinRefl
    ConvFwd xy rest ->
        case target x xy of
            Reveal x1 Refl ->
                joinStepL xy (confluentToChurchRosserR target source conf x1 rest)
    ConvBwd yx rest ->
        case source x yx of
            Reveal x1 Refl ->
                joinTransR conf x1 (MkJoin StarRefl (starSingle yx)) (confluentToChurchRosserR target source conf x1 rest)

-- | Retained-endpoint normal-form uniqueness for convertible normal forms.
confluentUniqueNFR ::
    forall {a} {r :: a -> a -> Type} {y :: a}.
    StepTarget r ->
    StepSource r ->
    ConfluentR r ->
    foreach (x :: a) ->
    Conv r x y ->
    NormalForm r x ->
    NormalForm r y ->
    x :~: y
confluentUniqueNFR target source conf x conv nfX nfY =
    case confluentToChurchRosserR target source conf x conv of
        MkJoin StarRefl StarRefl -> Refl
        MkJoin (StarStep step _) _ -> absurd (nfX step)
        MkJoin StarRefl (StarStep step _) -> absurd (nfY step)

-- | Retained-endpoint sandwich lemma lifting 'ConfluentR' from @p@ to @r@.
sandwichedConfluentR ::
    forall {a} {r :: a -> a -> Type} {p :: a -> a -> Type}.
    (forall {u :: a} {v :: a}. r u v -> p u v) ->
    (forall {u :: a} {v :: a}. p u v -> Star r u v) ->
    ConfluentR p ->
    ConfluentR r
sandwichedConfluentR toP fromP confP x xy xz =
    case confP x (starMap toP xy) (starMap toP xz) of
        MkJoin yw zw -> MkJoin (starIdem (starMap fromP yw)) (starIdem (starMap fromP zw))

-- | Zero-or-one step of a binary relation @r@ for weak simulation proofs.
data OptStep (r :: a -> a -> Type) (x :: a) (y :: a) where
    OptZero :: forall {a} {r :: a -> a -> Type} {x :: a}. OptStep r x x
    OptOne :: forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}. r x y -> OptStep r x y

-- | Embed a zero-or-one step into 'Star'.
optToStar :: forall {a} {r :: a -> a -> Type} {x :: a} {y :: a}. OptStep r x y -> Star r x y
optToStar OptZero = StarRefl
optToStar (OptOne step) = starSingle step

-- | Lift a 0-or-1-step weak simulation along @f@ to multi-step 'Star' derivations.
simWeakToStar ::
    forall {a} {b} {r :: a -> a -> Type} {s :: b -> b -> Type} (f :: a %U -> b) {x :: a} {y :: a}.
    (forall {u :: a} {v :: a}. r u v -> OptStep s (f u) (f v)) ->
    Star r x y ->
    Star s (f x) (f y)
simWeakToStar _ StarRefl = StarRefl
simWeakToStar sim (StarStep xy rest) =
    starTrans (optToStar (sim xy)) (simWeakToStar @f sim rest)
