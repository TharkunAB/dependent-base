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
    lookupPos (..),
    insertPos (..),
    deletePos (..),
    mapPosMap (..),
    sizePosMap (..),
    NatMap (..),
    emptyNatMap (..),
    lookupBin (..),
    insertBin (..),
    deleteBin (..),
    mapNatMap (..),
    sizeNatMap (..),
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

-- | Map a function over every stored value in a 'PosMap'.
mapPosMap :: forall v w. (v -> w) -> PosMap v -> PosMap w
mapPosMap _ PEmpty = PEmpty
mapPosMap f (PNode mv l r) = PNode (fmapMaybe f mv) (mapPosMap f l) (mapPosMap f r)

-- | Count the entries stored in a 'PosMap'.
sizePosMap :: forall v. PosMap v -> Nat
sizePosMap PEmpty = Zero
sizePosMap (PNode Nothing l r) = plus (sizePosMap l) (sizePosMap r)
sizePosMap (PNode (Just _) l r) = Succ (plus (sizePosMap l) (sizePosMap r))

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

-- | Map a function over every stored value in a 'NatMap'.
mapNatMap :: forall v w. (v -> w) -> NatMap v -> NatMap w
mapNatMap f (MkNatMap mv pm) = MkNatMap (fmapMaybe f mv) (mapPosMap f pm)

-- | Count the entries stored in a 'NatMap'.
sizeNatMap :: forall v. NatMap v -> Nat
sizeNatMap (MkNatMap Nothing pm) = sizePosMap pm
sizeNatMap (MkNatMap (Just _) pm) = Succ (sizePosMap pm)
