{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Comparator-driven prefix tries ('Trie') keyed by @[k]@ with prefix
subtrie queries ('subTrie', 'keysWithPrefixTrie'), pruning compaction
('pruneTrie'), and verified lookup/insert/delete/map specification laws.
-}
module Data.Trie.Dependent (
    -- * Prefix trie type and operations
    Trie (..),
    emptyTrie (..),
    nullTrie,
    lookupTrie (..),
    insertTrie (..),
    deleteTrie (..),
    pruneTrie,
    mapTrie (..),
    mapMaybeTrie (..),
    subTrie,
    sizeTrie,
    toAscListTrie,
    keysWithPrefixTrie,
    fromListTrie,

    -- * Verified specification laws
    lookupTrieEmpty,
    lookupTrieInsertSame,
    lookupTrieDeleteSame,
    lookupTrieMap,
) where

import Data.Ord.Dependent (Ordering (..))
import Data.Relation.Dependent (IsTotalOrder (..))
import Data.Trie.Dependent.Internal (
    Trie (..),
    deleteChild (..),
    deleteTrie (..),
    emptyTrie (..),
    fromListTrie,
    insertChild (..),
    insertTrie (..),
    keysWithPrefixTrie,
    lookupChild (..),
    lookupTrie (..),
    mapChildren (..),
    mapMaybeTrie (..),
    mapTrie (..),
    nullTrie,
    pruneTrie,
    sizeTrie,
    subTrie,
    toAscListTrie,
 )
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude (Maybe (..))

-- | Looking up any key sequence in 'emptyTrie' returns 'Nothing'.
lookupTrieEmpty ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (ks :: [k]) ->
    lookupTrie cmp ks (MkTrie Nothing '[] :: Trie k v) :~: Nothing
lookupTrieEmpty _ [] = Refl
lookupTrieEmpty _ (_ : _) = Refl

-- | Looking up a key after inserting into a sorted child list finds the updated child.
lookupInsertChildSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (val :: v) ->
    foreach (children :: [(k, Trie k v)]) ->
    lookupChild cmp c cs (insertChild cmp c cs val children) :~: Just val
lookupInsertChildSame cmp to@(MkIsTotalOrder cmpRefl _ _ _) c cs val children = case children of
    [] ->
        case cmpRefl c of
            Refl -> lookupTrieInsertSame cmp to cs val (MkTrie Nothing [])
    ((k0, child) : rest) ->
        case cmp c k0 of
            LT ->
                case cmpRefl c of
                    Refl -> lookupTrieInsertSame cmp to cs val (MkTrie Nothing [])
            EQ -> lookupTrieInsertSame cmp to cs val child
            GT -> lookupInsertChildSame cmp to c cs val rest

-- | Looking up the exact key sequence just inserted returns @Just val@.
lookupTrieInsertSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (ks :: [k]) ->
    foreach (val :: v) ->
    foreach (t :: Trie k v) ->
    lookupTrie cmp ks (insertTrie cmp ks val t) :~: Just val
lookupTrieInsertSame _ _ [] _ (MkTrie _ _) = Refl
lookupTrieInsertSame cmp to (c : cs) val (MkTrie _ children) =
    lookupInsertChildSame cmp to c cs val children

-- | Looking up a key after deleting from a child list returns 'Nothing'.
lookupDeleteChildSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (children :: [(k, Trie k v)]) ->
    lookupChild cmp c cs (deleteChild cmp c cs children) :~: Nothing
lookupDeleteChildSame cmp to c cs children = case children of
    [] -> Refl
    ((k0, child) : rest) ->
        case cmp c k0 of
            LT -> Refl
            EQ -> lookupTrieDeleteSame cmp to cs child
            GT -> lookupDeleteChildSame cmp to c cs rest

-- | Looking up a key immediately after deleting it returns 'Nothing'.
lookupTrieDeleteSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (ks :: [k]) ->
    foreach (t :: Trie k v) ->
    lookupTrie cmp ks (deleteTrie cmp ks t) :~: Nothing
lookupTrieDeleteSame _ _ [] (MkTrie _ _) = Refl
lookupTrieDeleteSame cmp to (c : cs) (MkTrie _ children) =
    lookupDeleteChildSame cmp to c cs children

-- | Looking up a key in a mapped child list commutes with 'mapMaybeTrie'.
lookupMapChild ::
    forall {k} {a} {b}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (f :: a -> b) ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (children :: [(k, Trie k a)]) ->
    lookupChild cmp c cs (mapChildren f children)
        :~: mapMaybeTrie f (lookupChild cmp c cs children)
lookupMapChild cmp f c cs children = case children of
    [] -> Refl
    ((k0, child) : rest) ->
        case cmp c k0 of
            LT -> Refl
            EQ -> lookupTrieMap cmp f cs child
            GT -> lookupMapChild cmp f c cs rest

-- | Lookup commutes with 'mapTrie' across all key sequences.
lookupTrieMap ::
    forall {k} {a} {b}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (f :: a -> b) ->
    foreach (ks :: [k]) ->
    foreach (t :: Trie k a) ->
    lookupTrie cmp ks (mapTrie f t) :~: mapMaybeTrie f (lookupTrie cmp ks t)
lookupTrieMap _ _ [] (MkTrie _ _) = Refl
lookupTrieMap cmp f (c : cs) (MkTrie _ children) =
    lookupMapChild cmp f c cs children
