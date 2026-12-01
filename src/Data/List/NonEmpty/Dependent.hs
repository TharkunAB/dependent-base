{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

-- | Certified operations and algebraic laws for 'Data.List.NonEmpty.NonEmpty'.
module Data.List.NonEmpty.Dependent (
    NonEmpty (..),
    headNE (..),
    tailNE (..),
    sizeNE (..),
    toListNE (..),
    appendNE (..),
    mapNE (..),
    nonEmpty (..),
    neCong,
    sizeToListNE,
    sizeAppendNE,
    appendAssocNE,
    mapIdNE,
    mapComposeNE,
    nonEmptyToList,
) where

import Data.Function.Dependent ((.))
import Data.List.Dependent (append (..), size (..))
import Data.List.Dependent.Properties (lengthAppendList, mapCompose, mapId)
import Data.List.NonEmpty.Dependent.Internal (
    NonEmpty (..),
    appendNE (..),
    headNE (..),
    mapNE (..),
    nonEmpty (..),
    sizeNE (..),
    tailNE (..),
    toListNE (..),
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent (cong, cong2, (:~:) (Refl))
import Prelude (Maybe (Just), id (..))

-- | Congruence in the tail of '(:|)' at a fixed head element.
neCong ::
    forall {a}.
    foreach (x :: a) ->
    forall {xs :: [a]} {ys :: [a]}.
    xs :~: ys -> (x :| xs) :~: (x :| ys)
neCong x eq = cong (x :|) eq

appendListAssoc ::
    forall a.
    foreach (xs :: [a]) ->
    foreach (ys :: [a]) ->
    foreach (zs :: [a]) ->
    append (append xs ys) zs :~: append xs (append ys zs)
appendListAssoc [] _ _ = Refl
appendListAssoc (x : xs) ys zs = cong (x :) (appendListAssoc xs ys zs)

-- | Converting a non-empty list to a list preserves its length.
sizeToListNE :: forall a. foreach (xs :: NonEmpty a) -> size (toListNE xs) :~: sizeNE xs
sizeToListNE (_ :| _) = Refl

-- | Concatenating two non-empty lists adds their lengths.
sizeAppendNE ::
    forall a.
    foreach (xs :: NonEmpty a) ->
    foreach (ys :: NonEmpty a) ->
    sizeNE (appendNE xs ys) :~: plus (sizeNE xs) (sizeNE ys)
sizeAppendNE (_ :| xs) (y :| ys) =
    cong Succ (lengthAppendList xs (y : ys))

-- | Concatenation of non-empty lists is associative.
appendAssocNE ::
    forall a.
    foreach (xs :: NonEmpty a) ->
    foreach (ys :: NonEmpty a) ->
    foreach (zs :: NonEmpty a) ->
    appendNE (appendNE xs ys) zs :~: appendNE xs (appendNE ys zs)
appendAssocNE (x :| xs) (y :| ys) (z :| zs) =
    neCong x (appendListAssoc xs (y : ys) (z : zs))

-- | Mapping 'id' over a non-empty list returns the input.
mapIdNE :: forall a. foreach (xs :: NonEmpty a) -> mapNE id xs :~: xs
mapIdNE (x :| xs) = neCong x (mapId xs)

-- | Mapping a composed function over a non-empty list agrees with sequential 'mapNE'.
mapComposeNE ::
    forall a b c.
    foreach (g :: b -> c) ->
    foreach (f :: a -> b) ->
    foreach (xs :: NonEmpty a) ->
    mapNE (g . f) xs :~: mapNE g (mapNE f xs)
mapComposeNE g f (_ :| xs) = cong2 (:|) Refl (mapCompose g f xs)

-- | Converting a non-empty list to a list and back recovers 'Just' the input.
nonEmptyToList ::
    forall a.
    foreach (xs :: NonEmpty a) ->
    nonEmpty (toListNE xs) :~: Just xs
nonEmptyToList (_ :| _) = Refl
