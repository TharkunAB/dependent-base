{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

{- | Certified sparse binary radix sets ('PosSet', 'NatSet') keyed by canonical
binary naturals ('Pos', 'BinNat') with O(log k) membership, insertion, pruning
deletion, union, intersection, and difference.
-}
module Data.NatSet.Dependent.Internal (
    PosSet (..),
    psNode (..),
    memberPos (..),
    insertPosSet (..),
    deletePosSet (..),
    unionPosSet (..),
    interPosSet (..),
    diffPosSet (..),
    sizePosSet (..),
    NatSet (..),
    emptyNatSet (..),
    memberBin (..),
    insertBinSet (..),
    deleteBinSet (..),
    unionNatSet (..),
    interNatSet (..),
    diffNatSet (..),
    sizeNatSet (..),
) where

import Data.Bool.Dependent (Bool (..), not (..), (&&) (..), (||) (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.NatMap.Dependent.Internal (BinNat (..), Pos (..))
import Prelude (Eq, Show)

{- | Sparse binary radix trie keyed by 'Pos'. Each internal node stores a
membership bit for 'POne' and subtrees for 'PX0' (even) and 'PX1' (odd).
-}
data PosSet
    = PSEmpty
    | PSNode Bool PosSet PosSet
    deriving (Eq, Show)

-- | Pruning smart constructor: collapses empty leaves back to 'PSEmpty'.
psNode :: Bool -> PosSet -> PosSet -> PosSet
psNode False PSEmpty PSEmpty = PSEmpty
psNode b l r = PSNode b l r

-- | Test membership of a positive binary key in a 'PosSet'.
memberPos :: Pos -> PosSet -> Bool
memberPos _ PSEmpty = False
memberPos POne (PSNode b _ _) = b
memberPos (PX0 p) (PSNode _ l _) = memberPos p l
memberPos (PX1 p) (PSNode _ _ r) = memberPos p r

-- | Insert a positive binary key into a 'PosSet'.
insertPosSet :: Pos -> PosSet -> PosSet
insertPosSet POne PSEmpty = PSNode True PSEmpty PSEmpty
insertPosSet (PX0 p) PSEmpty = PSNode False (insertPosSet p PSEmpty) PSEmpty
insertPosSet (PX1 p) PSEmpty = PSNode False PSEmpty (insertPosSet p PSEmpty)
insertPosSet POne (PSNode _ l r) = PSNode True l r
insertPosSet (PX0 p) (PSNode b l r) = PSNode b (insertPosSet p l) r
insertPosSet (PX1 p) (PSNode b l r) = PSNode b l (insertPosSet p r)

-- | Delete a positive binary key from a 'PosSet', pruning empty branches.
deletePosSet :: Pos -> PosSet -> PosSet
deletePosSet _ PSEmpty = PSEmpty
deletePosSet POne (PSNode _ l r) = psNode False l r
deletePosSet (PX0 p) (PSNode b l r) = psNode b (deletePosSet p l) r
deletePosSet (PX1 p) (PSNode b l r) = psNode b l (deletePosSet p r)

-- | Pointwise union of two 'PosSet's.
unionPosSet :: PosSet -> PosSet -> PosSet
unionPosSet PSEmpty s2 = s2
unionPosSet s1 PSEmpty = s1
unionPosSet (PSNode b1 l1 r1) (PSNode b2 l2 r2) =
    PSNode (b1 || b2) (unionPosSet l1 l2) (unionPosSet r1 r2)

-- | Pointwise intersection of two 'PosSet's, pruning empty branches.
interPosSet :: PosSet -> PosSet -> PosSet
interPosSet PSEmpty _ = PSEmpty
interPosSet _ PSEmpty = PSEmpty
interPosSet (PSNode b1 l1 r1) (PSNode b2 l2 r2) =
    psNode (b1 && b2) (interPosSet l1 l2) (interPosSet r1 r2)

-- | Pointwise set difference of two 'PosSet's, pruning empty branches.
diffPosSet :: PosSet -> PosSet -> PosSet
diffPosSet PSEmpty _ = PSEmpty
diffPosSet s1 PSEmpty = s1
diffPosSet (PSNode b1 l1 r1) (PSNode b2 l2 r2) =
    psNode (b1 && not b2) (diffPosSet l1 l2) (diffPosSet r1 r2)

-- | Count the elements stored in a 'PosSet'.
sizePosSet :: PosSet -> Nat
sizePosSet PSEmpty = Zero
sizePosSet (PSNode False l r) = plus (sizePosSet l) (sizePosSet r)
sizePosSet (PSNode True l r) = Succ (plus (sizePosSet l) (sizePosSet r))

-- | Sparse binary radix set keyed by 'BinNat' (zero slot plus positive radix trie).
data NatSet = MkNatSet Bool PosSet
    deriving (Eq, Show)

-- | The empty 'NatSet'.
emptyNatSet :: NatSet
emptyNatSet = MkNatSet False PSEmpty

-- | Test membership of a 'BinNat' key in a 'NatSet'.
memberBin :: BinNat -> NatSet -> Bool
memberBin BZero (MkNatSet z _) = z
memberBin (BPos p) (MkNatSet _ ps) = memberPos p ps

-- | Insert a 'BinNat' key into a 'NatSet'.
insertBinSet :: BinNat -> NatSet -> NatSet
insertBinSet BZero (MkNatSet _ ps) = MkNatSet True ps
insertBinSet (BPos p) (MkNatSet z ps) = MkNatSet z (insertPosSet p ps)

-- | Delete a 'BinNat' key from a 'NatSet'.
deleteBinSet :: BinNat -> NatSet -> NatSet
deleteBinSet BZero (MkNatSet _ ps) = MkNatSet False ps
deleteBinSet (BPos p) (MkNatSet z ps) = MkNatSet z (deletePosSet p ps)

-- | Union of two 'NatSet's.
unionNatSet :: NatSet -> NatSet -> NatSet
unionNatSet (MkNatSet z1 ps1) (MkNatSet z2 ps2) =
    MkNatSet (z1 || z2) (unionPosSet ps1 ps2)

-- | Intersection of two 'NatSet's.
interNatSet :: NatSet -> NatSet -> NatSet
interNatSet (MkNatSet z1 ps1) (MkNatSet z2 ps2) =
    MkNatSet (z1 && z2) (interPosSet ps1 ps2)

-- | Difference of two 'NatSet's.
diffNatSet :: NatSet -> NatSet -> NatSet
diffNatSet (MkNatSet z1 ps1) (MkNatSet z2 ps2) =
    MkNatSet (z1 && not z2) (diffPosSet ps1 ps2)

-- | Count the elements stored in a 'NatSet'.
sizeNatSet :: NatSet -> Nat
sizeNatSet (MkNatSet False ps) = sizePosSet ps
sizeNatSet (MkNatSet True ps) = Succ (sizePosSet ps)
