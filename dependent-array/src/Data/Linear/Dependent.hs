{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE NoImplicitPrelude #-}

{- | Minimal linear-type combinators ('Ur', 'LPair') for safe resource-owning
APIs without external package dependencies.
-}
module Data.Linear.Dependent (
    Ur (..),
    unur,
    mapUr,
    LPair (..),
    unLPair,
    lSwap,
) where

import Prelude (Eq, Show)

-- | Wrapper holding an unrestricted value inside a linear context.
data Ur a where
    Ur :: a -> Ur a

deriving instance (Eq a) => Eq (Ur a)
deriving instance (Show a) => Show (Ur a)

-- | Extract the unrestricted payload from a linear 'Ur' box.
unur :: Ur a %1 -> a
unur (Ur x) = x

-- | Map an unrestricted function over the payload of a linear 'Ur' box.
mapUr :: (a -> b) -> Ur a %1 -> Ur b
mapUr f (Ur x) = Ur (f x)

-- | Strictly linear pair consuming both components exactly once.
data LPair a b where
    LPair :: a %1 -> b %1 -> LPair a b

deriving instance (Eq a, Eq b) => Eq (LPair a b)
deriving instance (Show a, Show b) => Show (LPair a b)

-- | Eliminate a linear pair with a linear continuation.
unLPair :: LPair a b %1 -> (a %1 -> b %1 -> c) %1 -> c
unLPair (LPair a b) k = k a b

-- | Swap the components of a linear pair.
lSwap :: LPair a b %1 -> LPair b a
lSwap (LPair a b) = LPair b a
