{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}

{- | Domain-indexed linear mutable disjoint-set (union-find) structures
('DisjointSet') backed by unboxed 'MutableByteArray#' parent and rank
arrays, combining @-XDependentTypes@ (statically bounded 'Data.Fin.Dependent.Fin'/'Ix' indices
with zero runtime bounds checks) with @-XLinearTypes@ (exclusive in-place
path halving, union-by-rank, and O(1) connected-component tracking).
-}
module Data.DisjointSet.Dependent (
    DisjointSet,
    Ix,
    allocDisjointSet,
    mkDisjointIx,
    sizeDisjointSet,
    numComponents,
    findIx,
    findFin,
    sameSetIx,
    sameSetFin,
    unionIx,
    unionFin,
    freezeComponents,
    consumeDisjointSet,
) where

import Data.Array.Dependent.Internal (Ix)
import Data.DisjointSet.Dependent.Internal (
    DisjointSet,
    allocDisjointSet,
    consumeDisjointSet,
    findFin,
    findIx,
    freezeComponents,
    mkDisjointIx,
    numComponents,
    sameSetFin,
    sameSetIx,
    sizeDisjointSet,
    unionFin,
    unionIx,
 )
