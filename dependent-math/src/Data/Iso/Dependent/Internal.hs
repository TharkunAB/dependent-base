{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

-- | Certified helper maps for type-semiring isomorphisms and embeddings.
module Data.Iso.Dependent.Internal (
    prodZeroLTo (..),
    prodZeroLFrom (..),
    prodZeroRTo (..),
    prodZeroRFrom (..),
    sumZeroLTo (..),
    sumZeroLFrom (..),
    sumZeroRTo (..),
    sumZeroRFrom (..),
    sumDistribProdTo (..),
    sumDistribProdFrom (..),
) where

import Data.Void (Void)
import Prelude (Either (..))

-- | Project the 'Void' component from a left-annihilated product.
prodZeroLTo :: forall a. (Void, a) -> Void
prodZeroLTo (v, _) = v

-- | Construct a left-annihilated product from 'Void' by empty case analysis.
prodZeroLFrom :: forall a. Void -> (Void, a)
prodZeroLFrom v = case v of {}

-- | Project the 'Void' component from a right-annihilated product.
prodZeroRTo :: forall a. (a, Void) -> Void
prodZeroRTo (_, v) = v

-- | Construct a right-annihilated product from 'Void' by empty case analysis.
prodZeroRFrom :: forall a. Void -> (a, Void)
prodZeroRFrom v = case v of {}

-- | Eliminate a left 'Void' summand from an 'Either'.
sumZeroLTo :: forall a. Either Void a -> a
sumZeroLTo (Left v) = case v of {}
sumZeroLTo (Right x) = x

-- | Inject a value into @Either Void a@.
sumZeroLFrom :: forall a. a -> Either Void a
sumZeroLFrom x = Right x

-- | Eliminate a right 'Void' summand from an 'Either'.
sumZeroRTo :: forall a. Either a Void -> a
sumZeroRTo (Left x) = x
sumZeroRTo (Right v) = case v of {}

-- | Inject a value into @Either a Void@.
sumZeroRFrom :: forall a. a -> Either a Void
sumZeroRFrom x = Left x

-- | Distribute a sum over a product: @Either (a, b) c -> (Either a c, Either b c)@.
sumDistribProdTo :: forall a b c. Either (a, b) c -> (Either a c, Either b c)
sumDistribProdTo (Left (x, y)) = (Left x, Left y)
sumDistribProdTo (Right z) = (Right z, Right z)

sumDistribProdLeft :: forall a b c. a -> Either b c -> Either (a, b) c
sumDistribProdLeft x (Left y) = Left (x, y)
sumDistribProdLeft _ (Right z) = Right z

sumDistribProdStep :: forall a b c. Either a c -> Either b c -> Either (a, b) c
sumDistribProdStep (Left x) r = sumDistribProdLeft x r
sumDistribProdStep (Right z) _ = Right z

-- | Left inverse of 'sumDistribProdTo'.
sumDistribProdFrom :: forall a b c. (Either a c, Either b c) -> Either (a, b) c
sumDistribProdFrom (l, r) = sumDistribProdStep l r
