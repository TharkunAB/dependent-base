{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}

{- | Domain-indexed bit-packed sets ('BitSet') and linear mutable bitsets
('MBitSet') backed by unboxed 'ByteArray#' and 'MutableByteArray#' words,
with zero runtime bounds checks, hardware 'popCnt#', word-at-a-time set
algebra, and zero-copy safe freezing.
-}
module Data.BitSet.Dependent (
    -- * Bitset types
    BitSet,
    MBitSet,
    Ix,
    mkBitIx,
    capacityBitSet,

    -- * Immutable construction and queries
    emptyBitSet,
    fullBitSet,
    singletonBitSet,
    singletonBitSetIx,
    fromListBitSet,
    fromIxListBitSet,
    testBitSetIx,
    testBitSet,
    testBitSetAt,
    insertBitSetIx,
    insertBitSet,
    deleteBitSetIx,
    deleteBitSet,
    popCountBitSet,
    nullBitSet,
    eqBitSet,
    isSubsetBitSet,
    toIxListBitSet,

    -- * Word-at-a-time set algebra
    unionBitSet,
    interBitSet,
    diffBitSet,
    xorBitSet,
    complementBitSet,

    -- * Linear mutable bitset operations
    allocMBitSet,
    thawBitSet,
    freezeMBitSet,
    readMBitIx,
    readMBit,
    setMBitIx,
    setMBit,
    clearMBitIx,
    clearMBit,
    toggleMBitIx,
    writeMBitIx,
) where

import Data.Array.Dependent.Internal (Ix, finToIx)
import Data.BitSet.Dependent.Internal (
    BitSet,
    MBitSet,
    allocMBitSet,
    capacityBitSet,
    clearMBit,
    clearMBitIx,
    complementBitSet,
    diffBitSet,
    emptyBitSet,
    eqBitSet,
    freezeMBitSet,
    fullBitSet,
    interBitSet,
    isSubsetBitSet,
    mkBitIx,
    nullBitSet,
    popCountBitSet,
    readMBit,
    readMBitIx,
    setMBit,
    setMBitIx,
    testBitSet,
    testBitSetAt,
    testBitSetIx,
    thawBitSet,
    toIxListBitSet,
    toggleMBitIx,
    unionBitSet,
    writeMBitIx,
    xorBitSet,
 )
import Data.Fin.Dependent (Fin)
import Data.Nat.Dependent (Nat)
import Prelude ()

-- | Build a singleton bitset containing only index @i@.
singletonBitSetIx :: foreach (n :: Nat) -> Ix n -> BitSet n
singletonBitSetIx n i = allocMBitSet n (\mbs -> freezeMBitSet (setMBitIx i mbs))

-- | Build a singleton bitset containing only 'Fin' index @i@.
singletonBitSet :: foreach (n :: Nat) -> Fin n -> BitSet n
singletonBitSet n i = singletonBitSetIx n (finToIx i)

-- | Build a bitset from a list of verified 'Ix' indices in a single linear pass.
fromIxListBitSet :: foreach (n :: Nat) -> [Ix n] -> BitSet n
fromIxListBitSet n ixs = allocMBitSet n (\mbs -> freezeMBitSet (go ixs mbs))
  where
    go :: [Ix n] -> MBitSet n %1 -> MBitSet n
    go [] mbs = mbs
    go (i : rest) mbs = go rest (setMBitIx i mbs)

-- | Build a bitset from a list of 'Fin' indices in a single linear pass.
fromListBitSet :: foreach (n :: Nat) -> [Fin n] -> BitSet n
fromListBitSet n fs = allocMBitSet n (\mbs -> freezeMBitSet (go fs mbs))
  where
    go :: [Fin n] -> MBitSet n %1 -> MBitSet n
    go [] mbs = mbs
    go (i : rest) mbs = go rest (setMBit i mbs)

-- | Return a copy of @bs@ with verified index @i@ set.
insertBitSetIx :: Ix n -> BitSet n -> BitSet n
insertBitSetIx i bs = thawBitSet bs (\mbs -> freezeMBitSet (setMBitIx i mbs))

-- | Return a copy of @bs@ with 'Fin' index @i@ set.
insertBitSet :: Fin n -> BitSet n -> BitSet n
insertBitSet i = insertBitSetIx (finToIx i)

-- | Return a copy of @bs@ with verified index @i@ cleared.
deleteBitSetIx :: Ix n -> BitSet n -> BitSet n
deleteBitSetIx i bs = thawBitSet bs (\mbs -> freezeMBitSet (clearMBitIx i mbs))

-- | Return a copy of @bs@ with 'Fin' index @i@ cleared.
deleteBitSet :: Fin n -> BitSet n -> BitSet n
deleteBitSet i = deleteBitSetIx (finToIx i)
