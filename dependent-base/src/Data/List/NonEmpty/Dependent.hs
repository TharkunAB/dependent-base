{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

-- | Certified operations and algebraic laws for 'Data.List.NonEmpty.NonEmpty'.
module Data.List.NonEmpty.Dependent (
    NonEmpty (..),
    head (..),
    tail (..),
    sizeNE (..),
    toListNE (..),
    appendNE (..),
    map (..),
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
import Data.List.Dependent (size (..), (++) (..))
import Data.List.Dependent.Properties (appendAssoc, lengthAppend, mapCompose, mapId)
import Data.List.NonEmpty (NonEmpty (..), head (..), map (..), tail (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent (cong, cong2, (:~:) (Refl))
import Prelude (Maybe (..), id (..))

-- | Count the elements of a non-empty list as a Peano natural.
sizeNE :: forall a. NonEmpty a -> Nat
sizeNE (_ :| xs) = Succ (size xs)

-- | Convert a non-empty list into an ordinary list.
toListNE :: forall a. NonEmpty a -> [a]
toListNE (x :| xs) = x : xs

-- | Concatenate two non-empty lists.
appendNE :: forall a. NonEmpty a -> NonEmpty a -> NonEmpty a
appendNE (x :| xs) (y :| ys) = x :| (xs ++ (y : ys))

-- | Construct a non-empty list from an ordinary list if it has a head.
nonEmpty :: forall a. [a] -> Maybe (NonEmpty a)
nonEmpty [] = Nothing
nonEmpty (x : xs) = Just (x :| xs)

-- | Congruence in the tail of '(:|)' at a fixed head element.
neCong ::
    forall {a}.
    foreach (x :: a) ->
    forall {xs :: [a]} {ys :: [a]}.
    xs :~: ys -> (x :| xs) :~: (x :| ys)
neCong x eq = cong (x :|) eq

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
    cong Succ (lengthAppend xs (y : ys))

-- | Concatenation of non-empty lists is associative.
appendAssocNE ::
    forall a.
    foreach (xs :: NonEmpty a) ->
    foreach (ys :: NonEmpty a) ->
    foreach (zs :: NonEmpty a) ->
    appendNE (appendNE xs ys) zs :~: appendNE xs (appendNE ys zs)
appendAssocNE (x :| xs) (y :| ys) (z :| zs) =
    neCong x (appendAssoc xs (y : ys) (z : zs))

-- | Mapping 'id' over a non-empty list returns the input.
mapIdNE :: forall a. foreach (xs :: NonEmpty a) -> map id xs :~: xs
mapIdNE (x :| xs) = neCong x (mapId xs)

-- | Mapping a composed function over a non-empty list agrees with sequential 'map'.
mapComposeNE ::
    forall a b c.
    foreach (g :: b -> c) ->
    foreach (f :: a -> b) ->
    foreach (xs :: NonEmpty a) ->
    map (g . f) xs :~: map g (map f xs)
mapComposeNE g f (_ :| xs) = cong2 (:|) Refl (mapCompose g f xs)

-- | Converting a non-empty list to a list and back recovers 'Just' the input.
nonEmptyToList ::
    forall a.
    foreach (xs :: NonEmpty a) ->
    nonEmpty (toListNE xs) :~: Just xs
nonEmptyToList (_ :| _) = Refl
