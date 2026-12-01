{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

-- | Certified total operations on 'Data.List.NonEmpty.NonEmpty'.
module Data.List.NonEmpty.Dependent.Internal (
    NonEmpty (..),
    headNE (..),
    tailNE (..),
    sizeNE (..),
    toListNE (..),
    appendNE (..),
    mapNE (..),
    nonEmpty (..),
) where

import Data.List.Dependent (append (..), map (..), size (..))
import Data.List.NonEmpty (NonEmpty (..))
import Data.Nat.Dependent (Nat (..))
import Prelude (Maybe (..))

-- | Extract the first element of a non-empty list.
headNE :: forall a. NonEmpty a -> a
headNE (x :| _) = x

-- | Extract the tail of a non-empty list.
tailNE :: forall a. NonEmpty a -> [a]
tailNE (_ :| xs) = xs

-- | Count the elements of a non-empty list as a Peano natural.
sizeNE :: forall a. NonEmpty a -> Nat
sizeNE (_ :| xs) = Succ (size xs)

-- | Convert a non-empty list into an ordinary list.
toListNE :: forall a. NonEmpty a -> [a]
toListNE (x :| xs) = x : xs

-- | Concatenate two non-empty lists.
appendNE :: forall a. NonEmpty a -> NonEmpty a -> NonEmpty a
appendNE (x :| xs) (y :| ys) = x :| append xs (y : ys)

-- | Apply a function to every element of a non-empty list.
mapNE :: forall a b. (a -> b) -> NonEmpty a -> NonEmpty b
mapNE f (x :| xs) = f x :| map f xs

-- | Construct a non-empty list from an ordinary list if it has a head.
nonEmpty :: forall a. [a] -> Maybe (NonEmpty a)
nonEmpty [] = Nothing
nonEmpty (x : xs) = Just (x :| xs)
