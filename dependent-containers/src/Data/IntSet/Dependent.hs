{- | Big-endian radix Patricia set ('IntSet') over machine 'Int' keys backed by
"Data.IntMap.Dependent".
-}
module Data.IntSet.Dependent (
    IntSet (..),
    empty,
    singleton,
    null,
    size,
    member,
    insert,
    delete,
    union,
    intersection,
    difference,
    toAscList,
    fromList,
    checkInvariant,
) where

import Data.IntMap.Dependent qualified as IM
import Prelude (Bool, Eq, Int, Show, fst, map, (.))

-- | Big-endian radix Patricia set of machine 'Int' keys.
newtype IntSet = MkIntSet {unIntSet :: IM.IntMap ()}
    deriving (Eq, Show)

-- | The empty 'IntSet'.
empty :: IntSet
empty = MkIntSet IM.empty

-- | Construct a singleton 'IntSet'.
singleton :: Int -> IntSet
singleton k = MkIntSet (IM.singleton k ())

-- | Test whether an 'IntSet' is empty.
null :: IntSet -> Bool
null = IM.null . unIntSet

-- | Count the keys stored in an 'IntSet'.
size :: IntSet -> Int
size = IM.size . unIntSet

-- | Test membership of a key in O(min(n, W)).
member :: Int -> IntSet -> Bool
member k = IM.member k . unIntSet

-- | Insert a key into an 'IntSet'.
insert :: Int -> IntSet -> IntSet
insert k (MkIntSet m) = MkIntSet (IM.insert k () m)

-- | Delete a key from an 'IntSet'.
delete :: Int -> IntSet -> IntSet
delete k (MkIntSet m) = MkIntSet (IM.delete k m)

-- | Set union of two 'IntSet's.
union :: IntSet -> IntSet -> IntSet
union (MkIntSet m1) (MkIntSet m2) = MkIntSet (IM.union m1 m2)

-- | Set intersection of two 'IntSet's.
intersection :: IntSet -> IntSet -> IntSet
intersection (MkIntSet m1) (MkIntSet m2) = MkIntSet (IM.intersection m1 m2)

-- | Set difference of two 'IntSet's.
difference :: IntSet -> IntSet -> IntSet
difference (MkIntSet m1) (MkIntSet m2) = MkIntSet (IM.difference m1 m2)

-- | Collect keys in ascending signed 'Int' order.
toAscList :: IntSet -> [Int]
toAscList = map fst . IM.toAscList . unIntSet

-- | Build an 'IntSet' from a list of keys.
fromList :: [Int] -> IntSet
fromList = go empty
  where
    go :: IntSet -> [Int] -> IntSet
    go acc [] = acc
    go acc (k : rest) = go (insert k acc) rest

-- | Verify all underlying Patricia trie invariants.
checkInvariant :: IntSet -> Bool
checkInvariant = IM.checkInvariant . unIntSet
