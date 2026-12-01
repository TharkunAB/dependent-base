{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

module LatticeFixtures (
    Tier (..),
    stepTier (..),
    slackTier (..),
    boolSlackUp (..),
    boolSlackDown (..),
    stepFlagsUp (..),
    stepFlagsDown (..),
) where

import Data.Bool.Dependent (Bool (..), (&&) (..), (||) (..))
import Data.Nat.Dependent (Nat (..))
import Prelude (Eq, Show)

data Tier = Low | Mid | High
    deriving (Eq, Show)

stepTier :: Tier -> Tier
stepTier Low = Mid
stepTier Mid = High
stepTier High = High

slackTier :: Tier -> Nat
slackTier Low = Succ (Succ Zero)
slackTier Mid = Succ Zero
slackTier High = Zero

boolSlackUp :: Bool -> Nat
boolSlackUp False = Succ Zero
boolSlackUp True = Zero

boolSlackDown :: Bool -> Nat
boolSlackDown True = Succ Zero
boolSlackDown False = Zero

stepFlagsUp :: [Bool] -> [Bool]
stepFlagsUp [] = []
stepFlagsUp (_ : []) = True : []
stepFlagsUp (x : y : rest) = True : (x || y) : rest

stepFlagsDown :: [Bool] -> [Bool]
stepFlagsDown [] = []
stepFlagsDown (_ : []) = False : []
stepFlagsDown (x : y : rest) = False : (x && y) : rest
