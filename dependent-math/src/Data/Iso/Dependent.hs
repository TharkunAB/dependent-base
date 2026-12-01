{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Certified type isomorphisms ('Iso'), embeddings ('Embed'), logical
equivalences t'Iff', structural congruences, and type-semiring bijections.
-}
module Data.Iso.Dependent (
    -- * Function extensionality hypothesis
    FunExt,

    -- * Logical equivalence t'Iff'
    Iff (..),
    iffRefl,
    iffSym,
    iffTrans,
    iffCongPair,
    iffCongEither,
    iffCongArr,

    -- * Faithful embeddings ('Embed')
    Embed (..),
    embedRefl,
    embedTrans,
    isoImpliesEmbed,
    embedImpliesIff,

    -- * Certified type isomorphisms ('Iso')
    Iso (..),
    isoRefl,
    isoSym,
    isoTrans,
    composeLeft,
    withIso,
    isoTo,
    isoFrom,
    isoCongPair,
    isoCongEither,
    isoCongMaybe,
    isoCongList,
    isoCongVec,

    -- * Type-semiring isomorphisms and exponential equivalences
    prodCommIso,
    prodAssocIso,
    prodUnitLIso,
    prodUnitRIso,
    prodZeroLIso,
    prodZeroRIso,
    sumCommIso,
    sumAssocIso,
    sumZeroLIso,
    sumZeroRIso,
    prodDistribEitherIso,
    prodDistribEitherLIso,
    sumDistribProd,
    currying,
    expSum,
    expProd,
    expUnit,
    expZero,
    expToUnit,
) where

import Data.Decision (Iff (..), Void, absurd)
import Data.Either.Dependent (bimapEither (..), either, sumAssocIso, sumCommIso)
import Data.Function.Dependent (const, id, (.))
import Data.Iso.Dependent.Internal (
    prodZeroLFrom (..),
    prodZeroLTo (..),
    prodZeroRFrom (..),
    prodZeroRTo (..),
    sumDistribProdFrom (..),
    sumDistribProdTo (..),
    sumZeroLFrom (..),
    sumZeroLTo (..),
    sumZeroRFrom (..),
    sumZeroRTo (..),
 )
import Data.Kind (Type)
import Data.List.Dependent (map (..))
import Data.Maybe.Dependent (fmapMaybe (..))
import Data.Nat.Dependent (Nat)
import Data.Tuple.Dependent (
    Iso (..),
    bimapPair (..),
    composeLeft,
    curry,
    fst,
    isoRefl,
    isoSym,
    isoTrans,
    prodAssocIso,
    prodCommIso,
    prodDistribEitherIso,
    prodDistribEitherLIso,
    prodUnitLIso,
    prodUnitRIso,
    snd,
    uncurry,
 )
import Data.Type.Equality.Dependent (U, cong, cong2, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..), mapVec (..))
import Prelude (Either (..), Maybe (..))

{- | Function extensionality stated as an explicit type hypothesis (no axiom).
Callers that require equality of functions take @FunExt a b@ as a parameter.
-}
type FunExt (a :: Type) (b :: Type) =
    forall (f :: a %U -> b) (g :: a %U -> b).
    (foreach (x :: a) -> f x :~: g x) -> f :~: g

-- | Reflexivity of logical equivalence.
iffRefl :: forall a. Iff a a
iffRefl = Iff id id

-- | Symmetry of logical equivalence.
iffSym :: forall a b. Iff a b -> Iff b a
iffSym (Iff f g) = Iff g f

-- | Transitivity of logical equivalence.
iffTrans :: forall a b c. Iff a b -> Iff b c -> Iff a c
iffTrans (Iff f1 g1) (Iff f2 g2) = Iff (f2 . f1) (g1 . g2)

-- | Congruence of product types under t'Iff'.
iffCongPair :: forall a a' b b'. Iff a a' -> Iff b b' -> Iff (a, b) (a', b')
iffCongPair (Iff fa ga) (Iff fb gb) = Iff (bimapPair fa fb) (bimapPair ga gb)

-- | Congruence of sum types under t'Iff'.
iffCongEither ::
    forall a a' b b'.
    Iff a a' -> Iff b b' -> Iff (Either a b) (Either a' b')
iffCongEither (Iff fa ga) (Iff fb gb) = Iff (bimapEither fa fb) (bimapEither ga gb)

-- | Congruence of function types under t'Iff' (contravariant in the domain).
iffCongArr :: forall a a' b b'. Iff a a' -> Iff b b' -> Iff (a -> b) (a' -> b')
iffCongArr (Iff fa ga) (Iff fb gb) = Iff (\h -> fb . h . ga) (\h -> gb . h . fa)

-- | Faithful embedding witness: @a@ embeds into @b@ with a left inverse.
data Embed a b where
    MkEmbed ::
        foreach (to :: a -> b) ->
        foreach (from :: b -> a) ->
        (foreach (x :: a) -> from (to x) :~: x) ->
        Embed a b

-- | Forget the right-inverse proof of an 'Iso' to obtain an 'Embed'.
isoImpliesEmbed :: forall a b. Iso a b -> Embed a b
isoImpliesEmbed (MkIso to from gf _) = MkEmbed to from gf

-- | Reflexivity of faithful embeddings.
embedRefl :: forall a. Embed a a
embedRefl = isoImpliesEmbed isoRefl

-- | Transitivity of faithful embeddings.
embedTrans :: forall a b c. Embed a b -> Embed b c -> Embed a c
embedTrans (MkEmbed f g gf) (MkEmbed h k kh) =
    MkEmbed @a @c (h . f) (g . k) (composeLeft f g h k gf kh)

-- | Forget the left-inverse proof of an 'Embed' to obtain an t'Iff'.
embedImpliesIff :: forall a b. Embed a b -> Iff a b
embedImpliesIff (MkEmbed to from _) = Iff to from

-- | Eliminate an 'Iso' with access to its retained maps and both inverse laws.
withIso ::
    forall a b r.
    Iso a b ->
    ( foreach (to :: a -> b) ->
      foreach (from :: b -> a) ->
      (foreach (x :: a) -> from (to x) :~: x) ->
      (foreach (y :: b) -> to (from y) :~: y) ->
      r
    ) ->
    r
withIso (MkIso to from gf fg) k = k to from gf fg

-- | Extract the forward function from an 'Iso'.
isoTo :: forall a b. Iso a b -> a -> b
isoTo (MkIso to _ _ _) = to

-- | Extract the backward function from an 'Iso'.
isoFrom :: forall a b. Iso a b -> b -> a
isoFrom (MkIso _ from _ _) = from

pairCongRT ::
    forall {a} {a'} {b} {b'}.
    foreach (fa :: a -> a') ->
    foreach (ga :: a' -> a) ->
    foreach (fb :: b -> b') ->
    foreach (gb :: b' -> b) ->
    (foreach (x :: a) -> ga (fa x) :~: x) ->
    (foreach (y :: b) -> gb (fb y) :~: y) ->
    foreach (p :: (a, b)) ->
    bimapPair ga gb (bimapPair fa fb p) :~: p
pairCongRT _ _ _ _ gfa gfb (x, y) = cong2 (,) (gfa x) (gfb y)

-- | Lift two isomorphisms across product types @(a, b)@.
isoCongPair :: forall a a' b b'. Iso a a' -> Iso b b' -> Iso (a, b) (a', b')
isoCongPair (MkIso fa ga gfa fga) (MkIso fb gb gfb fgb) =
    MkIso
        (bimapPair fa fb)
        (bimapPair ga gb)
        (pairCongRT fa ga fb gb gfa gfb)
        (pairCongRT ga fa gb fb fga fgb)

eitherCongRT ::
    forall {a} {a'} {b} {b'}.
    foreach (fa :: a -> a') ->
    foreach (ga :: a' -> a) ->
    foreach (fb :: b -> b') ->
    foreach (gb :: b' -> b) ->
    (foreach (x :: a) -> ga (fa x) :~: x) ->
    (foreach (y :: b) -> gb (fb y) :~: y) ->
    foreach (e :: Either a b) ->
    bimapEither ga gb (bimapEither fa fb e) :~: e
eitherCongRT _ _ _ _ gfa _ (Left x) = cong Left (gfa x)
eitherCongRT _ _ _ _ _ gfb (Right y) = cong Right (gfb y)

-- | Lift two isomorphisms across sum types @Either a b@.
isoCongEither ::
    forall a a' b b'.
    Iso a a' -> Iso b b' -> Iso (Either a b) (Either a' b')
isoCongEither (MkIso fa ga gfa fga) (MkIso fb gb gfb fgb) =
    MkIso
        (bimapEither fa fb)
        (bimapEither ga gb)
        (eitherCongRT fa ga fb gb gfa gfb)
        (eitherCongRT ga fa gb fb fga fgb)

maybeCongRT ::
    forall {a} {b}.
    foreach (f :: a -> b) ->
    foreach (g :: b -> a) ->
    (foreach (x :: a) -> g (f x) :~: x) ->
    foreach (mx :: Maybe a) ->
    fmapMaybe g (fmapMaybe f mx) :~: mx
maybeCongRT _ _ _ Nothing = Refl
maybeCongRT _ _ gf (Just x) = cong Just (gf x)

-- | Lift an isomorphism across 'Maybe'.
isoCongMaybe :: forall a b. Iso a b -> Iso (Maybe a) (Maybe b)
isoCongMaybe (MkIso f g gf fg) =
    MkIso
        (fmapMaybe f)
        (fmapMaybe g)
        (maybeCongRT f g gf)
        (maybeCongRT g f fg)

listCongRT ::
    forall {a} {b}.
    foreach (f :: a -> b) ->
    foreach (g :: b -> a) ->
    (foreach (x :: a) -> g (f x) :~: x) ->
    foreach (xs :: [a]) ->
    map g (map f xs) :~: xs
listCongRT _ _ _ [] = Refl
listCongRT f g gf (x : xs) = cong2 (:) (gf x) (listCongRT f g gf xs)

-- | Lift an isomorphism across ordinary lists @[a]@.
isoCongList :: forall a b. Iso a b -> Iso [a] [b]
isoCongList (MkIso f g gf fg) =
    MkIso
        (map f)
        (map g)
        (listCongRT f g gf)
        (listCongRT g f fg)

vecCongRT ::
    forall {a} {b} {n :: Nat}.
    foreach (f :: a -> b) ->
    foreach (g :: b -> a) ->
    (foreach (x :: a) -> g (f x) :~: x) ->
    foreach (xs :: Vec a n) ->
    mapVec g (mapVec f xs) :~: xs
vecCongRT f g gf xs = case xs of
    VNil -> Refl
    VCons x rest -> cong2 VCons (gf x) (vecCongRT f g gf rest)

-- | Lift an isomorphism across length-indexed vectors @Vec a n@.
isoCongVec :: forall a b (n :: Nat). Iso a b -> Iso (Vec a n) (Vec b n)
isoCongVec (MkIso f g gf fg) =
    MkIso
        (\xs -> mapVec f xs)
        (\ys -> mapVec g ys)
        (vecCongRT f g gf)
        (vecCongRT g f fg)

prodZeroLFromTo :: forall a. foreach (p :: (Void, a)) -> prodZeroLFrom (prodZeroLTo p) :~: p
prodZeroLFromTo (v, _) = case v of {}

prodZeroLToFrom :: forall a. foreach (v :: Void) -> prodZeroLTo (prodZeroLFrom @a v) :~: v
prodZeroLToFrom v = case v of {}

-- | Left zero of product types: @(Void, a)@ is isomorphic to 'Void'.
prodZeroLIso :: forall a. Iso (Void, a) Void
prodZeroLIso = MkIso prodZeroLTo prodZeroLFrom prodZeroLFromTo (prodZeroLToFrom @a)

prodZeroRFromTo :: forall a. foreach (p :: (a, Void)) -> prodZeroRFrom (prodZeroRTo p) :~: p
prodZeroRFromTo (_, v) = case v of {}

prodZeroRToFrom :: forall a. foreach (v :: Void) -> prodZeroRTo (prodZeroRFrom @a v) :~: v
prodZeroRToFrom v = case v of {}

-- | Right zero of product types: @(a, Void)@ is isomorphic to 'Void'.
prodZeroRIso :: forall a. Iso (a, Void) Void
prodZeroRIso = MkIso prodZeroRTo prodZeroRFrom prodZeroRFromTo (prodZeroRToFrom @a)

sumZeroLFromTo :: forall a. foreach (e :: Either Void a) -> sumZeroLFrom (sumZeroLTo e) :~: e
sumZeroLFromTo (Left v) = case v of {}
sumZeroLFromTo (Right _) = Refl

sumZeroLToFrom :: forall a. foreach (x :: a) -> sumZeroLTo (sumZeroLFrom x) :~: x
sumZeroLToFrom _ = Refl

-- | Left identity of sum types: @Either Void a@ is isomorphic to @a@.
sumZeroLIso :: forall a. Iso (Either Void a) a
sumZeroLIso = MkIso sumZeroLTo sumZeroLFrom sumZeroLFromTo sumZeroLToFrom

sumZeroRFromTo :: forall a. foreach (e :: Either a Void) -> sumZeroRFrom (sumZeroRTo e) :~: e
sumZeroRFromTo (Left _) = Refl
sumZeroRFromTo (Right v) = case v of {}

sumZeroRToFrom :: forall a. foreach (x :: a) -> sumZeroRTo (sumZeroRFrom x) :~: x
sumZeroRToFrom _ = Refl

-- | Right identity of sum types: @Either a Void@ is isomorphic to @a@.
sumZeroRIso :: forall a. Iso (Either a Void) a
sumZeroRIso = MkIso sumZeroRTo sumZeroRFrom sumZeroRFromTo sumZeroRToFrom

sumDistribProdRT ::
    forall a b c.
    foreach (e :: Either (a, b) c) ->
    sumDistribProdFrom (sumDistribProdTo e) :~: e
sumDistribProdRT (Left (_, _)) = Refl
sumDistribProdRT (Right _) = Refl

-- | Embedding of sums over products: @Either (a, b) c@ embeds into @(Either a c, Either b c)@.
sumDistribProd :: forall a b c. Embed (Either (a, b) c) (Either a c, Either b c)
sumDistribProd = MkEmbed sumDistribProdTo sumDistribProdFrom sumDistribProdRT

-- | Currying equivalence between curried and uncurried functions.
currying :: forall a b c. Iff (a -> b -> c) ((a, b) -> c)
currying = Iff uncurry curry

-- | Functions out of a sum are equivalent to pairs of functions.
expSum :: forall a b c. Iff (Either a b -> c) (a -> c, b -> c)
expSum = Iff (\f -> (f . Left, f . Right)) (\(f, g) -> either f g)

-- | Functions into a product are equivalent to pairs of functions.
expProd :: forall a b c. Iff (c -> (a, b)) (c -> a, c -> b)
expProd = Iff (\f -> (fst . f, snd . f)) (\(f, g) x -> (f x, g x))

-- | Functions from unit are equivalent to their codomain.
expUnit :: forall a. Iff (() -> a) a
expUnit = Iff (\f -> f ()) const

-- | Functions from 'Void' are equivalent to unit.
expZero :: forall a. Iff (Void -> a) ()
expZero = Iff (const ()) (\() -> absurd)

-- | Functions into unit are equivalent to unit.
expToUnit :: forall a. Iff (a -> ()) ()
expToUnit = Iff (const ()) (\() _ -> ())
