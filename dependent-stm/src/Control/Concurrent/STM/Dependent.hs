{-# LANGUAGE DependentTypes #-}

{- | Umbrella module re-exporting core @GHC.Conc.Sync@ STM primitives alongside
invariant-carrying 'InvTVar', synchronizing 'DTMVar', and capacity-indexed
'DTBQueue'.
-}
module Control.Concurrent.STM.Dependent (
    -- * Core STM primitives from base
    STM,
    TVar,
    atomically,
    retry,
    orElse,

    -- * Invariant-carrying TVars and DTMVars
    module Control.Concurrent.STM.Invariant.Dependent,

    -- * Capacity-indexed bounded FIFO queues
    module Control.Concurrent.STM.TBQueue.Dependent,
) where

import Control.Concurrent.STM.Invariant.Dependent
import Control.Concurrent.STM.TBQueue.Dependent
import GHC.Conc.Sync (STM, TVar, atomically, orElse, retry)
