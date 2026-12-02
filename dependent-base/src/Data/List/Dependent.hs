{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

-- | Certified total operations on ordinary Haskell lists.
module Data.List.Dependent (
    size (..),
    (++) (..),
    map (..),
    List.foldr (..),
    zip (..),
    zipWith (..),
    reverse (..),
    shunt (..),
    reverseShunt (..),
    takeSize (..),
) where

import Data.Nat.Dependent (Nat (..))
import GHC.Internal.List qualified as List
import Prelude (map, reverse, zip, zipWith, (++))

-- | Count the cells of a list without inspecting its elements.
size :: forall a. [a] -> Nat
size [] = Zero
size (_ : xs) = Succ (size xs)

-- | Reverse a list onto an accumulator by structural recursion.
shunt :: forall a. [a] -> [a] -> [a]
shunt [] acc = acc
shunt (x : xs) acc = shunt xs (x : acc)

-- | Reverse a list using 'shunt' with an empty initial accumulator.
reverseShunt :: forall a. [a] -> [a]
reverseShunt xs = shunt xs []

-- | Take at most @n@ elements from the front of a list.
takeSize :: forall a. Nat -> [a] -> [a]
takeSize Zero _ = []
takeSize (Succ _) [] = []
takeSize (Succ n) (x : xs) = x : takeSize n xs
