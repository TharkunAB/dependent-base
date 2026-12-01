{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Intrinsically ordered finite maps ('Map') backed by bound-indexed binary
search trees ('BST').
-}
module Data.Map.Dependent (
    -- * Map type
    Map,
    empty,
    singleton,
    null,
    size,
    lookup,
    member,
    insert,
    fromList,
    toAscList,
    mapValues,
    toPlain,

    -- * Re-exported functional model and lookup laws
    PlainBST (..),
    lookupPlain (..),
    insertPlain (..),
    lookupPlainEmpty,
    lookupPlainInsertSame,
    lookupPlainInsertOther,
) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat)
import Data.Ord.Dependent (Ordering)
import Data.Relation.Dependent (IsTotalOrder)
import Data.Tree.BST.Dependent (
    BST,
    Ext (..),
    PlainBST (..),
    emptyBST,
    insertBST,
    insertPlain (..),
    lookupBST,
    lookupPlain (..),
    lookupPlainEmpty,
    lookupPlainInsertOther,
    lookupPlainInsertSame,
    mapBST,
    nullBST,
    singletonBST,
    sizeBST,
    toAscListBST,
    toPlainBST,
 )
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Bool (..), Maybe (..))

-- | Finite map ordered by comparator @cmp@ with strict @NegInf@ and @PosInf@ bounds.
type Map :: forall {k}. (k %U -> k %U -> Ordering) -> Type -> Type
type Map cmp v = BST cmp NegInf PosInf v

-- | The empty map.
empty :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v
empty = emptyBST

-- | Construct a map with one key-value entry.
singleton ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {v}.
    foreach (k0 :: k) ->
    v ->
    Map cmp v
singleton k0 val = singletonBST k0 val Refl Refl

-- | Test whether a map is empty.
null :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v -> Bool
null = nullBST

-- | Count the entries stored in a map.
size :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v -> Nat
size = sizeBST

-- | Look up key @q@ in a map.
lookup ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    Map cmp v ->
    Maybe v
lookup = lookupBST

-- | Test whether key @q@ is present in a map.
member ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    Map cmp v ->
    Bool
member cmp q m = case lookup cmp q m of
    Nothing -> False
    Just _ -> True

-- | Insert or update @(q, val)@ in a map.
insert ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (q :: k) ->
    v ->
    Map cmp v ->
    Map cmp v
insert cmp ord q val m = insertBST cmp ord q val Refl Refl m

-- | Build a map from a list of key-value pairs; later duplicates replace earlier ones.
fromList ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    [(k, v)] ->
    Map cmp v
fromList cmp ord = go empty
  where
    go :: Map cmp v -> [(k, v)] -> Map cmp v
    go acc [] = acc
    go acc ((k0, val) : rest) = go (insert cmp ord k0 val acc) rest

-- | Collect the key-value entries of a map in ascending key order.
toAscList :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v -> [(k, v)]
toAscList = toAscListBST

-- | Map a function over every stored value in a map.
mapValues ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {v} {w}.
    (v -> w) ->
    Map cmp v ->
    Map cmp w
mapValues = mapBST

-- | Erase the bound proofs of a map to obtain its 'PlainBST' functional model.
toPlain :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v -> PlainBST k v
toPlain = toPlainBST
