{- | Big-endian radix Patricia trie ('IntMap') keyed by machine 'Int' with path
compression, statically non-empty internal branches ('BinTree'), O(min(n, W))
lookup/insert/delete/set operations, and a structural invariant verifier.
-}
module Data.IntMap.Dependent (
    -- * Patricia trie types
    Prefix,
    Mask,
    BinTree (..),
    IntMap (..),

    -- * Construction and queries
    empty,
    singleton,
    null,
    size,
    lookup,
    member,

    -- * Insertion, deletion, and mapping
    insert,
    insertWith,
    delete,
    map,

    -- * Set-like combine operations
    union,
    unionWith,
    intersection,
    intersectionWith,
    difference,

    -- * Conversions and invariant check
    toAscList,
    fromList,
    checkInvariant,
) where

import Data.Bits (
    bit,
    complement,
    countLeadingZeros,
    finiteBitSize,
    xor,
    (.&.),
    (.|.),
 )
import Data.Kind (Type)
import Prelude (
    Bool (..),
    Eq (..),
    Int,
    Maybe (..),
    Ord (..),
    Show,
    Word,
    const,
    fromIntegral,
    (&&),
    (+),
    (-),
 )

{- Note [Statically non-empty big-endian Patricia trie]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Okasaki and Gill (1998), 'IntMap' stores keys in a path-compressed
big-endian binary radix trie. Separating non-empty subtrees ('BinTree') from
the outer wrapper ('IntMap = Nil | NonEmpty !(BinTree v)') makes empty internal
'Bin' children unrepresentable by construction.

Every signed 'Int' key @k@ is mapped monotonically into an unsigned 'Word' key
@keyOf k = fromIntegral k `xor` signBit@, where @signBit@ flips the most
significant bit. Consequently @a < b@ in signed 'Int' order holds if and only
if @keyOf a < keyOf b@ in unsigned 'Word' order, so every 'Bin' node places
strictly smaller signed keys on the left and strictly larger signed keys on the
right without a special negative-root branch.
-}

-- | Common high-order bit prefix stored at an internal Patricia node.
type Prefix = Word

-- | Single-bit power-of-two branching mask stored at an internal Patricia node.
type Mask = Word

-- | Non-empty big-endian Patricia subtree; internal branches can never be empty.
data BinTree (v :: Type)
    = Tip !Int v
    | Bin !Prefix !Mask !(BinTree v) !(BinTree v)
    deriving (Eq, Show)

-- | Big-endian radix Patricia map keyed by machine 'Int'.
data IntMap (v :: Type)
    = Nil
    | NonEmpty !(BinTree v)
    deriving (Eq, Show)

-- | Most significant bit of 'Word', used to flip signed 'Int' order into unsigned 'Word' order.
signBit :: Word
signBit = bit (finiteBitSize (0 :: Word) - 1)
{-# INLINE signBit #-}

-- | Order-preserving bijection from signed 'Int' to unsigned 'Word'.
keyOf :: Int -> Word
keyOf k = fromIntegral k `xor` signBit
{-# INLINE keyOf #-}

-- | Test whether bit @m@ is zero in unsigned key @w@.
zeroBit :: Word -> Mask -> Bool
zeroBit w m = (w .&. m) == 0
{-# INLINE zeroBit #-}

-- | Clear branching bit @m@ and all lower bits of @w@ to extract the prefix above @m@.
maskPrefix :: Word -> Mask -> Prefix
maskPrefix w m = w .&. complement ((m - 1) .|. m)
{-# INLINE maskPrefix #-}

-- | Test whether unsigned key @w@ disagrees with prefix @p@ above branching bit @m@.
nomatch :: Word -> Prefix -> Mask -> Bool
nomatch w p m = maskPrefix w m /= p
{-# INLINE nomatch #-}

-- | Highest differing bit between two distinct prefixes @p1@ and @p2@.
branchMask :: Prefix -> Prefix -> Mask
branchMask p1 p2 =
    bit (finiteBitSize (0 :: Word) - 1 - countLeadingZeros (p1 `xor` p2))
{-# INLINE branchMask #-}

-- | Big-endian prefix comparison: a larger mask branches higher (closer to the root).
shorter :: Mask -> Mask -> Bool
shorter m1 m2 = m1 > m2
{-# INLINE shorter #-}

-- | Join two disjoint non-empty subtrees whose prefixes @p1 /= p2@ diverge at @branchMask p1 p2@.
link :: Prefix -> BinTree v -> Prefix -> BinTree v -> BinTree v
link p1 t1 p2 t2 =
    let m = branchMask p1 p2
        p = maskPrefix p1 m
     in if zeroBit p1 m
            then Bin p m t1 t2
            else Bin p m t2 t1
{-# INLINE link #-}

-- | Recombine two potentially empty subtrees into an 'IntMap', pruning empty branches.
joinBin :: Prefix -> Mask -> IntMap v -> IntMap v -> IntMap v
joinBin _ _ Nil r = r
joinBin _ _ l Nil = l
joinBin p m (NonEmpty l) (NonEmpty r) = NonEmpty (Bin p m l r)
{-# INLINE joinBin #-}

-- | The empty 'IntMap'.
empty :: forall v. IntMap v
empty = Nil

-- | Construct a singleton 'IntMap'.
singleton :: forall v. Int -> v -> IntMap v
singleton k v = NonEmpty (Tip k v)

-- | Test whether an 'IntMap' is empty.
null :: forall v. IntMap v -> Bool
null Nil = True
null (NonEmpty _) = False

-- | Count the entries stored in an 'IntMap'.
size :: forall v. IntMap v -> Int
size Nil = 0
size (NonEmpty t) = go t
  where
    go :: BinTree v -> Int
    go (Tip _ _) = 1
    go (Bin _ _ l r) = go l + go r

-- | Look up key @k@ in O(min(n, W)).
lookup :: forall v. Int -> IntMap v -> Maybe v
lookup _ Nil = Nothing
lookup k (NonEmpty t0) = go (keyOf k) t0
  where
    go :: Word -> BinTree v -> Maybe v
    go !kw t = case t of
        Tip k' v
            | k == k' -> Just v
            | True -> Nothing
        Bin p m l r
            | nomatch kw p m -> Nothing
            | zeroBit kw m -> go kw l
            | True -> go kw r

-- | Test whether key @k@ belongs to an 'IntMap'.
member :: forall v. Int -> IntMap v -> Bool
member k m = case lookup k m of
    Nothing -> False
    Just _ -> True

-- | Insert or overwrite @(k, v)@ in an 'IntMap'.
insert :: forall v. Int -> v -> IntMap v -> IntMap v
insert = insertWith const

-- | Insert @(k, v)@, combining @f new old@ when @k@ is already present.
insertWith :: forall v. (v -> v -> v) -> Int -> v -> IntMap v -> IntMap v
insertWith _ k v Nil = NonEmpty (Tip k v)
insertWith f k v (NonEmpty t0) = NonEmpty (go (keyOf k) t0)
  where
    go :: Word -> BinTree v -> BinTree v
    go !kw t = case t of
        Tip k' v'
            | k == k' -> Tip k (f v v')
            | True -> link kw (Tip k v) (keyOf k') t
        Bin p m l r
            | nomatch kw p m -> link kw (Tip k v) p t
            | zeroBit kw m -> Bin p m (go kw l) r
            | True -> Bin p m l (go kw r)

-- | Delete key @k@ from an 'IntMap', pruning empty branches.
delete :: forall v. Int -> IntMap v -> IntMap v
delete _ Nil = Nil
delete k (NonEmpty t0) = go (keyOf k) t0
  where
    go :: Word -> BinTree v -> IntMap v
    go !kw t = case t of
        Tip k' _
            | k == k' -> Nil
            | True -> NonEmpty t
        Bin p m l r
            | nomatch kw p m -> NonEmpty t
            | zeroBit kw m -> joinBin p m (go kw l) (NonEmpty r)
            | True -> joinBin p m (NonEmpty l) (go kw r)

-- | Map a function over every value stored in an 'IntMap' without modifying keys or structure.
map :: forall v w. (v -> w) -> IntMap v -> IntMap w
map _ Nil = Nil
map f (NonEmpty t) = NonEmpty (go t)
  where
    go :: BinTree v -> BinTree w
    go (Tip k v) = Tip k (f v)
    go (Bin p m l r) = Bin p m (go l) (go r)

-- | Left-biased union of two 'IntMap's.
union :: forall v. IntMap v -> IntMap v -> IntMap v
union = unionWith const

-- | Union of two 'IntMap's, combining colliding values with @f left right@.
unionWith :: forall v. (v -> v -> v) -> IntMap v -> IntMap v -> IntMap v
unionWith _ Nil t2 = t2
unionWith _ t1 Nil = t1
unionWith f (NonEmpty t1) (NonEmpty t2) = NonEmpty (go t1 t2)
  where
    go :: BinTree v -> BinTree v -> BinTree v
    go (Tip k v) r = case insertWith f k v (NonEmpty r) of
        NonEmpty t' -> t'
        Nil -> Tip k v
    go l (Tip k v) = case insertWith (\new old -> f old new) k v (NonEmpty l) of
        NonEmpty t' -> t'
        Nil -> Tip k v
    go tL@(Bin p1 m1 l1 r1) tR@(Bin p2 m2 l2 r2)
        | shorter m1 m2 = union1
        | shorter m2 m1 = union2
        | p1 == p2 = Bin p1 m1 (go l1 l2) (go r1 r2)
        | True = link p1 tL p2 tR
      where
        union1
            | nomatch p2 p1 m1 = link p1 tL p2 tR
            | zeroBit p2 m1 = Bin p1 m1 (go l1 tR) r1
            | True = Bin p1 m1 l1 (go r1 tR)
        union2
            | nomatch p1 p2 m2 = link p1 tL p2 tR
            | zeroBit p1 m2 = Bin p2 m2 (go tL l2) r2
            | True = Bin p2 m2 l2 (go tL r2)

-- | Left-biased intersection of two 'IntMap's.
intersection :: forall v w. IntMap v -> IntMap w -> IntMap v
intersection = intersectionWith const

-- | Intersection of two 'IntMap's, combining values at common keys with @f@.
intersectionWith :: forall v w z. (v -> w -> z) -> IntMap v -> IntMap w -> IntMap z
intersectionWith _ Nil _ = Nil
intersectionWith _ _ Nil = Nil
intersectionWith f (NonEmpty t1) (NonEmpty t2) = go t1 t2
  where
    go :: BinTree v -> BinTree w -> IntMap z
    go (Tip k v) r = case lookup k (NonEmpty r) of
        Nothing -> Nil
        Just w -> NonEmpty (Tip k (f v w))
    go l (Tip k w) = case lookup k (NonEmpty l) of
        Nothing -> Nil
        Just v -> NonEmpty (Tip k (f v w))
    go tL@(Bin p1 m1 l1 r1) tR@(Bin p2 m2 l2 r2)
        | shorter m1 m2 = inter1
        | shorter m2 m1 = inter2
        | p1 == p2 = joinBin p1 m1 (go l1 l2) (go r1 r2)
        | True = Nil
      where
        inter1
            | nomatch p2 p1 m1 = Nil
            | zeroBit p2 m1 = go l1 tR
            | True = go r1 tR
        inter2
            | nomatch p1 p2 m2 = Nil
            | zeroBit p1 m2 = go tL l2
            | True = go tL r2

-- | Difference @difference m1 m2@ removes every key present in @m2@ from @m1@.
difference :: forall v w. IntMap v -> IntMap w -> IntMap v
difference Nil _ = Nil
difference m1 Nil = m1
difference (NonEmpty t1) (NonEmpty t2) = go t1 t2
  where
    go :: BinTree v -> BinTree w -> IntMap v
    go tL@(Tip k _) r = case lookup k (NonEmpty r) of
        Nothing -> NonEmpty tL
        Just _ -> Nil
    go l (Tip k _) = delete k (NonEmpty l)
    go tL@(Bin p1 m1 l1 r1) tR@(Bin p2 m2 l2 r2)
        | shorter m1 m2 = diff1
        | shorter m2 m1 = diff2
        | p1 == p2 = joinBin p1 m1 (go l1 l2) (go r1 r2)
        | True = NonEmpty tL
      where
        diff1
            | nomatch p2 p1 m1 = NonEmpty tL
            | zeroBit p2 m1 = joinBin p1 m1 (go l1 tR) (NonEmpty r1)
            | True = joinBin p1 m1 (NonEmpty l1) (go r1 tR)
        diff2
            | nomatch p1 p2 m2 = NonEmpty tL
            | zeroBit p1 m2 = go tL l2
            | True = go tL r2

-- | Collect entries in ascending signed 'Int' key order.
toAscList :: forall v. IntMap v -> [(Int, v)]
toAscList Nil = []
toAscList (NonEmpty t) = go t []
  where
    go :: BinTree v -> [(Int, v)] -> [(Int, v)]
    go (Tip k v) acc = (k, v) : acc
    go (Bin _ _ l r) acc = go l (go r acc)

-- | Build an 'IntMap' from key-value pairs; later duplicates overwrite earlier ones.
fromList :: forall v. [(Int, v)] -> IntMap v
fromList = go empty
  where
    go :: IntMap v -> [(Int, v)] -> IntMap v
    go acc [] = acc
    go acc ((k, v) : rest) = go (insert k v acc) rest

{- | Verify all big-endian Patricia invariants:
(1) every mask is a power of two;
(2) every prefix has no bits set at or below its mask;
(3) every child mask is strictly smaller than its parent mask;
(4) every key in the left subtree matches the prefix with bit @m == 0@, and
    every key in the right subtree matches the prefix with bit @m /= 0@.
-}
checkInvariant :: forall v. IntMap v -> Bool
checkInvariant Nil = True
checkInvariant (NonEmpty root) = go Nothing root
  where
    isPowerOfTwo :: Mask -> Bool
    isPowerOfTwo m = m /= 0 && (m .&. (m - 1)) == 0

    allMatch :: Prefix -> Mask -> Bool -> BinTree v -> Bool
    allMatch p m wantZero t = case t of
        Tip k _ ->
            let kw = keyOf k
             in not (nomatch kw p m) && zeroBit kw m == wantZero
        Bin _ _ l r -> allMatch p m wantZero l && allMatch p m wantZero r

    not :: Bool -> Bool
    not True = False
    not False = True

    go :: Maybe Mask -> BinTree v -> Bool
    go _ (Tip _ _) = True
    go parentMask (Bin p m l r) =
        isPowerOfTwo m
            && maskPrefix p m == p
            && (case parentMask of Nothing -> True; Just pm -> pm > m)
            && allMatch p m True l
            && allMatch p m False r
            && go (Just m) l
            && go (Just m) r
