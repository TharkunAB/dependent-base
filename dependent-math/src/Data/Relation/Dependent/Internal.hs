{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

-- | Certified total comparison functions for 'Bool' and 'Ordering'.
module Data.Relation.Dependent.Internal (
    compareBool (..),
    compareOrdering (..),
) where

import Prelude (Bool (..), Ordering (..))

-- | Total order comparator on 'Bool' with @False < True@.
compareBool :: Bool -> Bool -> Ordering
compareBool False False = EQ
compareBool False True = LT
compareBool True False = GT
compareBool True True = EQ

-- | Total order comparator on 'Ordering' with @LT < EQ < GT@.
compareOrdering :: Ordering -> Ordering -> Ordering
compareOrdering LT LT = EQ
compareOrdering LT EQ = LT
compareOrdering LT GT = LT
compareOrdering EQ LT = GT
compareOrdering EQ EQ = EQ
compareOrdering EQ GT = LT
compareOrdering GT LT = GT
compareOrdering GT EQ = GT
compareOrdering GT GT = EQ
