{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Intrinsically ordered finite sets ('Set') implemented as unit-valued maps
over bound-indexed binary search trees.

Operations that construct or modify sets ('insert', 'fromList') require an
explicit 'IsTotalOrder' witness for @cmp@. Read-only queries ('member') assume
@cmp@ satisfies the same strict total order laws.
-}
module Data.Set.Dependent (
    Set,
    empty,
    singleton,
    null,
    size,
    member,
    insert,
    fromList,
    toAscList,
) where

import Data.Kind (Type)
import Data.List.Dependent (map)
import Data.Map.Dependent qualified as M
import Data.Nat.Dependent (Nat)
import Data.Ord.Dependent (Ordering)
import Data.Relation.Dependent (IsTotalOrder)
import Data.Tuple.Dependent (fst)
import Data.Type.Equality.Dependent (U)
import Prelude (Bool)

-- | Finite set ordered by comparator @cmp@.
type Set :: forall {k}. (k %U -> k %U -> Ordering) -> Type
type Set cmp = M.Map cmp ()

-- | The empty set.
empty :: forall {k} {cmp :: k %U -> k %U -> Ordering}. Set cmp
empty = M.empty

-- | Construct a singleton set.
singleton ::
    forall {k} {cmp :: k %U -> k %U -> Ordering}.
    foreach (k0 :: k) ->
    Set cmp
singleton k0 = M.singleton k0 ()

-- | Test whether a set is empty.
null :: forall {k} {cmp :: k %U -> k %U -> Ordering}. Set cmp -> Bool
null = M.null

-- | Count the elements in a set.
size :: forall {k} {cmp :: k %U -> k %U -> Ordering}. Set cmp -> Nat
size = M.size

-- | Test whether key @q@ belongs to a set. Assumes @cmp@ is a strict total order.
member ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    Set cmp ->
    Bool
member = M.member

-- | Insert key @q@ into a set using an 'IsTotalOrder' witness for @cmp@.
insert ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (q :: k) ->
    Set cmp ->
    Set cmp
insert cmp ord q s = M.insert cmp ord q () s

-- | Build a set from a list of elements using an 'IsTotalOrder' witness for @cmp@.
fromList ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    [k] ->
    Set cmp
fromList cmp ord = go empty
  where
    go :: Set cmp -> [k] -> Set cmp
    go acc [] = acc
    go acc (k0 : rest) = go (insert cmp ord k0 acc) rest

-- | Collect the elements of a set in ascending order.
toAscList :: forall {k} {cmp :: k %U -> k %U -> Ordering}. Set cmp -> [k]
toAscList s = map fst (M.toAscList s)
