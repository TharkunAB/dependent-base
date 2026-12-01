{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

-- | Certified additive slack lifting for finite-height fixed points over lists.
module Data.Lattice.FixedPoint.Dependent.Internal (
    listSlack (..),
) where

import Data.Nat.Dependent (Nat (..), plus (..))
import Prelude ()

-- | Sum an element slack measure across a list.
listSlack :: forall a. (a -> Nat) -> [a] -> Nat
listSlack _ [] = Zero
listSlack f (x : xs) = plus (f x) (listSlack f xs)
