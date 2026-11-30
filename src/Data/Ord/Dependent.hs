{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

-- | Certified total operations on 'Ordering'.
module Data.Ord.Dependent (
    Ordering (..),
    flipOrdering (..),
) where

import Prelude (Ordering (..))

{- | Swap 'LT' and 'GT'. For a total order, comparing @b@ with @a@ gives
@flipOrdering@ of the result of comparing @a@ with @b@.
-}
flipOrdering :: Ordering -> Ordering
flipOrdering LT = GT
flipOrdering EQ = EQ
flipOrdering GT = LT
