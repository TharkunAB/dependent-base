{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

{- | Certified canonical binary natural keys ('Pos', 'BinNat') and sparse
binary radix tries ('PosMap', 'NatMap').
-}
module Data.NatMap.Dependent.Internal (
    Pos (..),
    BinNat (..),
    succPos (..),
    succBin (..),
    posToNat (..),
    binToNat (..),
    natToBin (..),
    PosMap (..),
    pNode (..),
    unionMaybe (..),
    lookupPos (..),
    insertPos (..),
    deletePos (..),
    adjustPos (..),
    unionWithPos (..),
    mapPosMap (..),
    sizePosMap (..),
    foldrWithKeyPos,
    NatMap (..),
    emptyNatMap (..),
    lookupBin (..),
    insertBin (..),
    deleteBin (..),
    adjustBin (..),
    mapNatMap (..),
    sizeNatMap (..),
    lookupNat (..),
    insertNat (..),
    deleteNat (..),
    adjustNat (..),
    unionWithNat (..),
    foldrWithKeyBin,
    foldrWithKeyNat,
) where

import Data.Decision (Dec (..), DecEq (..))
import Data.Maybe.Dependent (fmapMaybe (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude (Eq, Maybe (..), Show)

{- | Canonical positive binary natural numbers in LSB-first representation:
@POne@ is 1, @PX0 p@ is @2 * p@, and @PX1 p@ is @2 * p + 1@. Every positive
integer has a unique representation without leading zeros.
-}
data Pos
    = POne
    | PX0 Pos
    | PX1 Pos
    deriving (Eq, Show)

-- | Canonical non-negative binary natural numbers.
data BinNat
    = BZero
    | BPos Pos
    deriving (Eq, Show)

instance DecEq Pos where
    decEq POne POne = Yes Refl
    decEq POne (PX0 _) = No (\case {})
    decEq POne (PX1 _) = No (\case {})
    decEq (PX0 _) POne = No (\case {})
    decEq (PX0 p) (PX0 q) = case decEq p q of
        Yes Refl -> Yes Refl
        No neq -> No (\case Refl -> neq Refl)
    decEq (PX0 _) (PX1 _) = No (\case {})
    decEq (PX1 _) POne = No (\case {})
    decEq (PX1 _) (PX0 _) = No (\case {})
    decEq (PX1 p) (PX1 q) = case decEq p q of
        Yes Refl -> Yes Refl
        No neq -> No (\case Refl -> neq Refl)

instance DecEq BinNat where
    decEq BZero BZero = Yes Refl
    decEq BZero (BPos _) = No (\case {})
    decEq (BPos _) BZero = No (\case {})
    decEq (BPos p) (BPos q) = case decEq p q of
        Yes Refl -> Yes Refl
        No neq -> No (\case Refl -> neq Refl)

-- | Increment a positive binary natural number.
succPos :: Pos -> Pos
succPos POne = PX0 POne
succPos (PX0 p) = PX1 p
succPos (PX1 p) = PX0 (succPos p)

-- | Increment a binary natural number.
succBin :: BinNat -> BinNat
succBin BZero = BPos POne
succBin (BPos p) = BPos (succPos p)

-- | Convert a positive binary natural number to Peano 'Nat'.
posToNat :: Pos -> Nat
posToNat POne = Succ Zero
posToNat (PX0 p) = plus (posToNat p) (posToNat p)
posToNat (PX1 p) = Succ (plus (posToNat p) (posToNat p))

-- | Convert a binary natural number to Peano 'Nat'.
binToNat :: BinNat -> Nat
binToNat BZero = Zero
binToNat (BPos p) = posToNat p

-- | Convert a Peano 'Nat' to its canonical binary representation.
natToBin :: Nat -> BinNat
natToBin Zero = BZero
natToBin (Succ n) = succBin (natToBin n)

-- | Sparse binary radix trie keyed by 'Pos'.
data PosMap v
    = PEmpty
    | PNode (Maybe v) (PosMap v) (PosMap v)
    deriving (Eq, Show)

-- | Smart constructor collapsing empty branches to 'PEmpty'.
pNode :: forall v. Maybe v -> PosMap v -> PosMap v -> PosMap v
pNode Nothing PEmpty PEmpty = PEmpty
pNode mv l r = PNode mv l r

-- | Combine two optional values with @f@ when both are present.
unionMaybe :: forall v. (v -> v -> v) -> Maybe v -> Maybe v -> Maybe v
unionMaybe _ Nothing my = my
unionMaybe _ (Just x) Nothing = Just x
unionMaybe f (Just x) (Just y) = Just (f x y)

-- | Look up a positive binary key in a 'PosMap'.
lookupPos :: forall v. Pos -> PosMap v -> Maybe v
lookupPos _ PEmpty = Nothing
lookupPos POne (PNode mv _ _) = mv
lookupPos (PX0 p) (PNode _ l _) = lookupPos p l
lookupPos (PX1 p) (PNode _ _ r) = lookupPos p r

-- | Insert or update a positive binary key in a 'PosMap'.
insertPos :: forall v. Pos -> v -> PosMap v -> PosMap v
insertPos POne val PEmpty = PNode (Just val) PEmpty PEmpty
insertPos (PX0 p) val PEmpty = PNode Nothing (insertPos p val PEmpty) PEmpty
insertPos (PX1 p) val PEmpty = PNode Nothing PEmpty (insertPos p val PEmpty)
insertPos POne val (PNode _ l r) = PNode (Just val) l r
insertPos (PX0 p) val (PNode mv l r) = PNode mv (insertPos p val l) r
insertPos (PX1 p) val (PNode mv l r) = PNode mv l (insertPos p val r)

-- | Delete a positive binary key from a 'PosMap', pruning empty subtrees.
deletePos :: forall v. Pos -> PosMap v -> PosMap v
deletePos _ PEmpty = PEmpty
deletePos POne (PNode _ l r) = pNode Nothing l r
deletePos (PX0 p) (PNode mv l r) = pNode mv (deletePos p l) r
deletePos (PX1 p) (PNode mv l r) = pNode mv l (deletePos p r)

-- | Update the value at a positive binary key with @f@, leaving the map unchanged if absent.
adjustPos :: forall v. (v -> v) -> Pos -> PosMap v -> PosMap v
adjustPos _ _ PEmpty = PEmpty
adjustPos f POne (PNode mv l r) = PNode (fmapMaybe f mv) l r
adjustPos f (PX0 p) (PNode mv l r) = PNode mv (adjustPos f p l) r
adjustPos f (PX1 p) (PNode mv l r) = PNode mv l (adjustPos f p r)

-- | Union of two 'PosMap's combining colliding values with @f@.
unionWithPos :: forall v. (v -> v -> v) -> PosMap v -> PosMap v -> PosMap v
unionWithPos _ PEmpty m2 = m2
unionWithPos _ (PNode mv l r) PEmpty = PNode mv l r
unionWithPos f (PNode mv1 l1 r1) (PNode mv2 l2 r2) =
    PNode (unionMaybe f mv1 mv2) (unionWithPos f l1 l2) (unionWithPos f r1 r2)

-- | Map a function over every stored value in a 'PosMap'.
mapPosMap :: forall v w. (v -> w) -> PosMap v -> PosMap w
mapPosMap _ PEmpty = PEmpty
mapPosMap f (PNode mv l r) = PNode (fmapMaybe f mv) (mapPosMap f l) (mapPosMap f r)

-- | Count the entries stored in a 'PosMap'.
sizePosMap :: forall v. PosMap v -> Nat
sizePosMap PEmpty = Zero
sizePosMap (PNode Nothing l r) = plus (sizePosMap l) (sizePosMap r)
sizePosMap (PNode (Just _) l r) = Succ (plus (sizePosMap l) (sizePosMap r))

-- | Right fold over every @(Pos, v)@ entry in a 'PosMap' in trie order.
foldrWithKeyPos :: forall v b. (Pos -> v -> b -> b) -> b -> PosMap v -> b
foldrWithKeyPos f = go (\p -> p)
  where
    go :: (Pos -> Pos) -> b -> PosMap v -> b
    go _ z PEmpty = z
    go prefix z (PNode mv l r) =
        let zR = go (\p -> prefix (PX1 p)) z r
            zLR = go (\p -> prefix (PX0 p)) zR l
         in case mv of
                Nothing -> zLR
                Just v -> f (prefix POne) v zLR

-- | Sparse binary radix trie keyed by non-negative 'BinNat' (or 'Nat').
data NatMap v = MkNatMap (Maybe v) (PosMap v)
    deriving (Eq, Show)

-- | The empty 'NatMap'.
emptyNatMap :: forall v. NatMap v
emptyNatMap = MkNatMap Nothing PEmpty

-- | Look up a 'BinNat' key in a 'NatMap'.
lookupBin :: forall v. BinNat -> NatMap v -> Maybe v
lookupBin BZero (MkNatMap mv _) = mv
lookupBin (BPos p) (MkNatMap _ pm) = lookupPos p pm

-- | Insert or update a 'BinNat' key in a 'NatMap'.
insertBin :: forall v. BinNat -> v -> NatMap v -> NatMap v
insertBin BZero val (MkNatMap _ pm) = MkNatMap (Just val) pm
insertBin (BPos p) val (MkNatMap mv pm) = MkNatMap mv (insertPos p val pm)

-- | Delete a 'BinNat' key from a 'NatMap'.
deleteBin :: forall v. BinNat -> NatMap v -> NatMap v
deleteBin BZero (MkNatMap _ pm) = MkNatMap Nothing pm
deleteBin (BPos p) (MkNatMap mv pm) = MkNatMap mv (deletePos p pm)

-- | Update the value at a 'BinNat' key with @f@, leaving the map unchanged if absent.
adjustBin :: forall v. (v -> v) -> BinNat -> NatMap v -> NatMap v
adjustBin f BZero (MkNatMap mv pm) = MkNatMap (fmapMaybe f mv) pm
adjustBin f (BPos p) (MkNatMap mv pm) = MkNatMap mv (adjustPos f p pm)

-- | Map a function over every stored value in a 'NatMap'.
mapNatMap :: forall v w. (v -> w) -> NatMap v -> NatMap w
mapNatMap f (MkNatMap mv pm) = MkNatMap (fmapMaybe f mv) (mapPosMap f pm)

-- | Count the entries stored in a 'NatMap'.
sizeNatMap :: forall v. NatMap v -> Nat
sizeNatMap (MkNatMap Nothing pm) = sizePosMap pm
sizeNatMap (MkNatMap (Just _) pm) = Succ (sizePosMap pm)

-- | Look up a Peano 'Nat' key in a 'NatMap'.
lookupNat :: forall v. Nat -> NatMap v -> Maybe v
lookupNat n m = lookupBin (natToBin n) m

-- | Insert or update a Peano 'Nat' key in a 'NatMap'.
insertNat :: forall v. Nat -> v -> NatMap v -> NatMap v
insertNat n val m = insertBin (natToBin n) val m

-- | Delete a Peano 'Nat' key from a 'NatMap'.
deleteNat :: forall v. Nat -> NatMap v -> NatMap v
deleteNat n m = deleteBin (natToBin n) m

-- | Update the value at a Peano 'Nat' key with @f@, leaving the map unchanged if absent.
adjustNat :: forall v. (v -> v) -> Nat -> NatMap v -> NatMap v
adjustNat f n m = adjustBin f (natToBin n) m

-- | Union of two 'NatMap's combining values at shared keys with @f@.
unionWithNat :: forall v. (v -> v -> v) -> NatMap v -> NatMap v -> NatMap v
unionWithNat f (MkNatMap mv1 pm1) (MkNatMap mv2 pm2) =
    MkNatMap (unionMaybe f mv1 mv2) (unionWithPos f pm1 pm2)

-- | Right fold over every @(BinNat, v)@ entry in a 'NatMap'.
foldrWithKeyBin :: forall v b. (BinNat -> v -> b -> b) -> b -> NatMap v -> b
foldrWithKeyBin f z (MkNatMap mv pm) =
    let zPos = foldrWithKeyPos (\p v acc -> f (BPos p) v acc) z pm
     in case mv of
            Nothing -> zPos
            Just v -> f BZero v zPos

-- | Right fold over every @(Nat, v)@ entry in a 'NatMap'.
foldrWithKeyNat :: forall v b. (Nat -> v -> b -> b) -> b -> NatMap v -> b
foldrWithKeyNat f = foldrWithKeyBin (\k v acc -> f (binToNat k) v acc)
