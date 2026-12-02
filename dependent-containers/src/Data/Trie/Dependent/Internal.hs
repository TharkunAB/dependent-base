{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

{- | Certified operations for comparator-driven prefix tries ('Trie') keyed by
lists @[k]@. Separating definitions into this module keeps
@-fwrite-source-equations@ isolated from proof modules that disable rewrite
rules.
-}
module Data.Trie.Dependent.Internal (
    Trie (..),
    emptyTrie (..),
    nullTrie,
    lookupChildAt (..),
    lookupChild (..),
    insertChildAt (..),
    insertChild (..),
    deleteChildAt (..),
    deleteChild (..),
    mapChildren (..),
    mapMaybeTrie (..),
    lookupTrie (..),
    insertTrie (..),
    deleteTrie (..),
    pruneTrie,
    mapTrie (..),
    subTrie,
    sizeTrie,
    toAscListTrie,
    keysWithPrefixTrie,
    fromListTrie,
) where

import Data.Nat.Dependent (Nat (..))
import Data.Ord.Dependent (Ordering (..))
import Prelude (Bool (..), Eq, Maybe (..), Show, map, (++))

-- | A prefix trie node holding an optional value and comparator-sorted children.
data Trie k v = MkTrie (Maybe v) [(k, Trie k v)]

deriving instance (Eq k, Eq v) => Eq (Trie k v)
deriving instance (Show k, Show v) => Show (Trie k v)

-- | The empty prefix trie.
emptyTrie :: Trie k v
emptyTrie = MkTrie Nothing []

-- | Return 'True' when a trie holds no stored values and no child branches.
nullTrie :: Trie k v -> Bool
nullTrie (MkTrie Nothing []) = True
nullTrie _ = False

-- | Continue 'lookupChild' after comparing edge label @c@ with child key @k0@.
lookupChildAt ::
    forall k v.
    Ordering ->
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    Trie k v ->
    [(k, Trie k v)] ->
    Maybe v
lookupChildAt LT _ _ _ _ _ = Nothing
lookupChildAt EQ cmp _ cs child _ = lookupTrie cmp cs child
lookupChildAt GT cmp c cs _ rest = lookupChild cmp c cs rest

-- | Look up key sequence @c : cs@ in a comparator-sorted child list.
lookupChild ::
    forall k v.
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    [(k, Trie k v)] ->
    Maybe v
lookupChild _ _ _ [] = Nothing
lookupChild cmp c cs ((k0, child) : rest) =
    lookupChildAt (cmp c k0) cmp c cs child rest

-- | Continue 'insertChild' after comparing edge label @c@ with child key @k0@.
insertChildAt ::
    forall k v.
    Ordering ->
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    v ->
    k ->
    Trie k v ->
    [(k, Trie k v)] ->
    [(k, Trie k v)]
insertChildAt LT cmp c cs v k0 child rest =
    (c, insertTrie cmp cs v (MkTrie Nothing [])) : (k0, child) : rest
insertChildAt EQ cmp _ cs v k0 child rest =
    (k0, insertTrie cmp cs v child) : rest
insertChildAt GT cmp c cs v k0 child rest =
    (k0, child) : insertChild cmp c cs v rest

-- | Insert or update a child subtrie in a comparator-sorted child list.
insertChild ::
    forall k v.
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    v ->
    [(k, Trie k v)] ->
    [(k, Trie k v)]
insertChild cmp c cs v [] = (c, insertTrie cmp cs v (MkTrie Nothing [])) : []
insertChild cmp c cs v ((k0, child) : rest) =
    insertChildAt (cmp c k0) cmp c cs v k0 child rest

-- | Continue 'deleteChild' after comparing edge label @c@ with child key @k0@.
deleteChildAt ::
    forall k v.
    Ordering ->
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    k ->
    Trie k v ->
    [(k, Trie k v)] ->
    [(k, Trie k v)]
deleteChildAt LT _ _ _ k0 child rest = (k0, child) : rest
deleteChildAt EQ cmp _ cs k0 child rest = (k0, deleteTrie cmp cs child) : rest
deleteChildAt GT cmp c cs k0 child rest = (k0, child) : deleteChild cmp c cs rest

-- | Delete a key suffix from a comparator-sorted child list.
deleteChild ::
    forall k v.
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    [(k, Trie k v)] ->
    [(k, Trie k v)]
deleteChild _ _ _ [] = []
deleteChild cmp c cs ((k0, child) : rest) =
    deleteChildAt (cmp c k0) cmp c cs k0 child rest

-- | Compact a trie by pruning all empty child subtrees.
pruneTrie :: Trie k v -> Trie k v
pruneTrie (MkTrie mv children) = MkTrie mv (pruneChildren children)
  where
    pruneChildren :: [(k, Trie k v)] -> [(k, Trie k v)]
    pruneChildren [] = []
    pruneChildren ((k0, child) : rest) =
        case pruneTrie child of
            MkTrie Nothing [] -> pruneChildren rest
            child' -> (k0, child') : pruneChildren rest

-- | Map a function over a 'Maybe' value (certified for 'Data.Trie.Dependent.lookupTrieMap').
mapMaybeTrie :: (a -> b) -> Maybe a -> Maybe b
mapMaybeTrie _ Nothing = Nothing
mapMaybeTrie f (Just x) = Just (f x)

-- | Map a function over every child subtrie while preserving child keys.
mapChildren :: (a -> b) -> [(k, Trie k a)] -> [(k, Trie k b)]
mapChildren _ [] = []
mapChildren f ((k0, child) : rest) = (k0, mapTrie f child) : mapChildren f rest

-- | Look up key sequence @ks@ in trie @t@.
lookupTrie :: forall k v. (k -> k -> Ordering) -> [k] -> Trie k v -> Maybe v
lookupTrie _ [] (MkTrie mv _) = mv
lookupTrie cmp (c : cs) (MkTrie _ children) =
    lookupChild cmp c cs children

-- | Insert or replace the value bound to key sequence @ks@.
insertTrie :: forall k v. (k -> k -> Ordering) -> [k] -> v -> Trie k v -> Trie k v
insertTrie _ [] v (MkTrie _ children) = MkTrie (Just v) children
insertTrie cmp (c : cs) v (MkTrie mv children) =
    MkTrie mv (insertChild cmp c cs v children)

-- | Delete key sequence @ks@ from trie @t@.
deleteTrie :: forall k v. (k -> k -> Ordering) -> [k] -> Trie k v -> Trie k v
deleteTrie _ [] (MkTrie _ children) = MkTrie Nothing children
deleteTrie cmp (c : cs) (MkTrie mv children) =
    MkTrie mv (deleteChild cmp c cs children)

-- | Apply a function to every stored value in a trie.
mapTrie :: (a -> b) -> Trie k a -> Trie k b
mapTrie f (MkTrie mv children) = MkTrie (mapMaybeTrie f mv) (mapChildren f children)

-- | Look up a single child edge for 'subTrie'.
findChildNode :: (k -> k -> Ordering) -> k -> [(k, Trie k v)] -> Maybe (Trie k v)
findChildNode _ _ [] = Nothing
findChildNode cmp c ((k0, child) : rest) =
    case cmp c k0 of
        LT -> Nothing
        EQ -> Just child
        GT -> findChildNode cmp c rest

-- | Return the subtrie rooted at prefix @prefix@, or 'emptyTrie' if absent.
subTrie :: (k -> k -> Ordering) -> [k] -> Trie k v -> Trie k v
subTrie _ [] t = t
subTrie cmp (c : cs) (MkTrie _ children) =
    case findChildNode cmp c children of
        Nothing -> emptyTrie
        Just child -> subTrie cmp cs child

-- | Count the total number of stored entries in a trie.
sizeTrie :: Trie k v -> Nat
sizeTrie trie = countTrie trie Zero
  where
    countTrie :: Trie k v -> Nat -> Nat
    countTrie (MkTrie mv children) rest = case mv of
        Nothing -> countChildren children rest
        Just _ -> Succ (countChildren children rest)

    countChildren :: [(k, Trie k v)] -> Nat -> Nat
    countChildren [] rest = rest
    countChildren ((_, child) : siblings) rest =
        countTrie child (countChildren siblings rest)

-- | Enumerate all @(key, value)@ pairs in ascending lexicographical key order.
toAscListTrie :: Trie k v -> [([k], v)]
toAscListTrie (MkTrie mv children) =
    let here = case mv of
            Nothing -> []
            Just v -> ([], v) : []
     in here ++ concatChildren children
  where
    concatChildren :: [(k, Trie k v)] -> [([k], v)]
    concatChildren [] = []
    concatChildren ((k0, child) : rest) =
        map (\(ks, v) -> (k0 : ks, v)) (toAscListTrie child) ++ concatChildren rest

-- | Enumerate all entries whose keys start with @prefix@ in ascending order.
keysWithPrefixTrie :: (k -> k -> Ordering) -> [k] -> Trie k v -> [([k], v)]
keysWithPrefixTrie cmp prefix t =
    map (\(suffix, v) -> (prefix ++ suffix, v)) (toAscListTrie (subTrie cmp prefix t))

-- | Build a trie from a list of @(key, value)@ entries (later entries win on ties).
fromListTrie :: (k -> k -> Ordering) -> [([k], v)] -> Trie k v
fromListTrie cmp = go emptyTrie
  where
    go !acc [] = acc
    go !acc ((ks, v) : rest) = go (insertTrie cmp ks v acc) rest
