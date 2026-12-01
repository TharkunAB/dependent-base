{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

-- | Certified algebraic operations used in "Data.Algebra.Dependent".
module Data.Algebra.Dependent.Internal (
    appendOrdering (..),
    foldrOp (..),
) where

import Prelude (Ordering (..))

-- | Lexicographic monoid multiplication on 'Ordering'.
appendOrdering :: Ordering -> Ordering -> Ordering
appendOrdering LT _ = LT
appendOrdering EQ y = y
appendOrdering GT _ = GT

-- | Right-associative fold of a binary operation with an explicit unit.
foldrOp :: forall a. (a -> a -> a) -> a -> [a] -> a
foldrOp _ e [] = e
foldrOp op e (x : xs) = op x (foldrOp op e xs)
