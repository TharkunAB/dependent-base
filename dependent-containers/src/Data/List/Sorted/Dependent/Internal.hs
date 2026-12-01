{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

-- | Certified insertion and insertion sort helpers over ordinary lists.
module Data.List.Sorted.Dependent.Internal (
    insertAt (..),
    insertBy (..),
    insertSort (..),
) where

import Prelude (Ordering (..))

-- | Continue 'insertBy' with the result of comparing @x@ with @y@.
insertAt :: forall a. Ordering -> (a -> a -> Ordering) -> a -> a -> [a] -> [a]
insertAt GT cmp x y ys = y : insertBy cmp x ys
insertAt LT _ x y ys = x : y : ys
insertAt EQ _ x y ys = x : y : ys

-- | Insert an element before the first element that is not smaller under @cmp@.
insertBy :: forall a. (a -> a -> Ordering) -> a -> [a] -> [a]
insertBy _ x [] = x : []
insertBy cmp x (y : ys) = insertAt (cmp x y) cmp x y ys

-- | Sort a list in ascending order under @cmp@ by structural insertion sort.
insertSort :: forall a. (a -> a -> Ordering) -> [a] -> [a]
insertSort _ [] = []
insertSort cmp (x : xs) = insertBy cmp x (insertSort cmp xs)
