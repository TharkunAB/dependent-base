{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

{- | Certified non-strict ordering predicate 'isNotGT' and Peano-rank order
'leNatBool' for intrinsically verified leftist priority queues.
-}
module Data.Heap.Dependent.Internal (
    isNotGT (..),
    leNatBool (..),
) where

import Data.Nat.Dependent (Nat (..))
import Data.Ord.Dependent (Ordering (..))
import Prelude (Bool (..))

-- | Non-strict ordering predicate: 'True' for 'LT' and 'EQ', 'False' for 'GT'.
isNotGT :: Ordering -> Bool
isNotGT LT = True
isNotGT EQ = True
isNotGT GT = False

-- | Boolean non-strict order @m <= n@ on Peano naturals.
leNatBool :: Nat -> Nat -> Bool
leNatBool Zero _ = True
leNatBool (Succ _) Zero = False
leNatBool (Succ m) (Succ n) = leNatBool m n
