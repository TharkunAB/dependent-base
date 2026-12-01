{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}

{- | Positive-capacity-indexed linear circular ring buffers ('RingBuffer')
combining @-XDependentTypes@ (statically positive capacity @LTNat Zero cap@)
with @-XLinearTypes@ (exclusive in-place O(1) double-ended push/pop,
overwriting push, logical indexing, and zero-reallocation storage).
-}
module Data.RingBuffer.Dependent (
    RingBuffer,
    allocRing,
    capacityRing,
    lengthRing,
    isEmptyRing,
    isFullRing,
    pushBackRing,
    pushFrontRing,
    pushOverwriteRing,
    popFrontRing,
    popBackRing,
    peekFrontRing,
    peekBackRing,
    indexRing,
    clearRing,
    toListRing,
    consumeRing,
) where

import Data.RingBuffer.Dependent.Internal (
    RingBuffer,
    allocRing,
    capacityRing,
    clearRing,
    consumeRing,
    indexRing,
    isEmptyRing,
    isFullRing,
    lengthRing,
    peekBackRing,
    peekFrontRing,
    popBackRing,
    popFrontRing,
    pushBackRing,
    pushFrontRing,
    pushOverwriteRing,
    toListRing,
 )
