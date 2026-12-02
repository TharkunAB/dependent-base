{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

{- | Certified extended-key bounds ('Ext') and plain algebraic binary search
tree operations ('PlainBST') for specification proofs.
-}
module Data.Tree.BST.Dependent.Internal (
    Ext (..),
    cmpExt (..),
    PlainBST (..),
    lookupPlainAt (..),
    lookupPlain (..),
    insertPlainAt (..),
    insertPlain (..),
    sizePlain (..),
    mapPlain (..),
    toAscListPlainOnto (..),
    toAscListPlain (..),
) where

import Data.Nat.Dependent (Nat (..), plus (..))
import Prelude (Eq, Maybe (..), Ordering (..), Show)

-- | Extended key domain adding strict negative and positive infinities.
data Ext k
    = NegInf
    | Key k
    | PosInf
    deriving (Eq, Show)

-- | Lift a key comparator @cmp@ to extended bounds @Ext k@.
cmpExt :: forall k. (k -> k -> Ordering) -> Ext k -> Ext k -> Ordering
cmpExt _ NegInf NegInf = EQ
cmpExt _ NegInf (Key _) = LT
cmpExt _ NegInf PosInf = LT
cmpExt _ (Key _) NegInf = GT
cmpExt cmp (Key x) (Key y) = cmp x y
cmpExt _ (Key _) PosInf = LT
cmpExt _ PosInf NegInf = GT
cmpExt _ PosInf (Key _) = GT
cmpExt _ PosInf PosInf = EQ

{- | Unindexed algebraic binary search tree used as the promotable functional
model for 'Data.Tree.BST.Dependent.BST' lookup specifications.
-}
data PlainBST k v
    = PLeaf
    | PNode k v (PlainBST k v) (PlainBST k v)
    deriving (Eq, Show)

-- | Continue 'lookupPlain' after comparing query @q@ with node key @k0@.
lookupPlainAt ::
    forall k v.
    Ordering ->
    (k -> k -> Ordering) ->
    k ->
    v ->
    PlainBST k v ->
    PlainBST k v ->
    Maybe v
lookupPlainAt LT cmp q _ l _ = lookupPlain cmp q l
lookupPlainAt EQ _ _ v _ _ = Just v
lookupPlainAt GT cmp q _ _ r = lookupPlain cmp q r

-- | Search a 'PlainBST' for key @q@ under comparator @cmp@.
lookupPlain :: forall k v. (k -> k -> Ordering) -> k -> PlainBST k v -> Maybe v
lookupPlain _ _ PLeaf = Nothing
lookupPlain cmp q (PNode k0 v l r) = lookupPlainAt (cmp q k0) cmp q v l r

-- | Continue 'insertPlain' after comparing @q@ with node key @k0@.
insertPlainAt ::
    forall k v.
    Ordering ->
    (k -> k -> Ordering) ->
    k ->
    v ->
    k ->
    v ->
    PlainBST k v ->
    PlainBST k v ->
    PlainBST k v
insertPlainAt LT cmp q val k0 v0 l r = PNode k0 v0 (insertPlain cmp q val l) r
insertPlainAt EQ _ _ val k0 _ l r = PNode k0 val l r
insertPlainAt GT cmp q val k0 v0 l r = PNode k0 v0 l (insertPlain cmp q val r)

-- | Insert or update @(q, val)@ in a 'PlainBST' under comparator @cmp@.
insertPlain :: forall k v. (k -> k -> Ordering) -> k -> v -> PlainBST k v -> PlainBST k v
insertPlain _ q val PLeaf = PNode q val PLeaf PLeaf
insertPlain cmp q val (PNode k0 v0 l r) = insertPlainAt (cmp q k0) cmp q val k0 v0 l r

-- | Count the entries of a 'PlainBST'.
sizePlain :: forall k v. PlainBST k v -> Nat
sizePlain PLeaf = Zero
sizePlain (PNode _ _ l r) = Succ (plus (sizePlain l) (sizePlain r))

-- | Apply a function to every stored value in a 'PlainBST'.
mapPlain :: forall k v w. (v -> w) -> PlainBST k v -> PlainBST k w
mapPlain _ PLeaf = PLeaf
mapPlain f (PNode k0 v l r) = PNode k0 (f v) (mapPlain f l) (mapPlain f r)

-- | Prepend the key-value entries of a 'PlainBST' in ascending order onto @rest@.
toAscListPlainOnto :: forall k v. PlainBST k v -> [(k, v)] -> [(k, v)]
toAscListPlainOnto PLeaf rest = rest
toAscListPlainOnto (PNode k0 v l r) rest = toAscListPlainOnto l ((k0, v) : toAscListPlainOnto r rest)

-- | Collect the key-value entries of a 'PlainBST' by linear in-order traversal.
toAscListPlain :: forall k v. PlainBST k v -> [(k, v)]
toAscListPlain t = toAscListPlainOnto t []
