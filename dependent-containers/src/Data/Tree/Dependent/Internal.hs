{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

-- | Certified rose tree datatype and total recursive operations.
module Data.Tree.Dependent.Internal (
    Tree (..),
    rootLabel (..),
    subForest (..),
    sizeTree (..),
    sizeForest (..),
    flattenTree (..),
    flattenForest (..),
    mapTree (..),
    mapForest (..),
) where

import Data.List.Dependent (append (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Prelude (Eq, Show)

-- | Non-empty multi-way (rose) tree.
data Tree a = Node a [Tree a]
    deriving (Eq, Show)

-- | Return the root label of a rose tree.
rootLabel :: forall a. Tree a -> a
rootLabel (Node x _) = x

-- | Return the immediate child forest of a rose tree.
subForest :: forall a. Tree a -> [Tree a]
subForest (Node _ ts) = ts

-- | Count the nodes of a rose tree.
sizeTree :: forall a. Tree a -> Nat
sizeTree (Node _ ts) = Succ (sizeForest ts)

-- | Count the total nodes of a forest of rose trees.
sizeForest :: forall a. [Tree a] -> Nat
sizeForest [] = Zero
sizeForest (t : ts) = plus (sizeTree t) (sizeForest ts)

-- | List all labels of a rose tree in pre-order.
flattenTree :: forall a. Tree a -> [a]
flattenTree (Node x ts) = x : flattenForest ts

-- | List all labels of a forest in pre-order.
flattenForest :: forall a. [Tree a] -> [a]
flattenForest [] = []
flattenForest (t : ts) = append (flattenTree t) (flattenForest ts)

-- | Map a function over every label in a rose tree.
mapTree :: forall a b. (a -> b) -> Tree a -> Tree b
mapTree f (Node x ts) = Node (f x) (mapForest f ts)

-- | Map a function over every label in a forest.
mapForest :: forall a b. (a -> b) -> [Tree a] -> [Tree b]
mapForest _ [] = []
mapForest f (t : ts) = mapTree f t : mapForest f ts
