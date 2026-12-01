{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE StandaloneDeriving #-}

{- | Length-indexed linear vectors ('LVec') combining @-XDependentTypes@
(compile-time Peano length tracking and total 'Fin' indexing) with
@linear-base@ ('Consumable', 'Dupable', 'Movable', linear 'Data.Functor.Linear.Functor', t'Ur',
and standard linear pairs @(,)@).
-}
module Data.Vec.Linear.Dependent (
    LVec (..),
    lHeadVec,
    lTailVec,
    lUnconsVec,
    lSnocVec,
    lAppendVec,
    lMapVec,
    lZipVec,
    lUnzipVec,
    lZipWithVec,
    lReverseVec,
    lFoldlVec,
    lFoldrVec,
    lReplicateVec,
    lTabulateVec,
    lSwapAtVec,
    lModifyAtVec,
    lSplitAtVec,
    fromVecLVec,
    toVecLVec,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Functor.Linear qualified as Data
import Data.Linear.Dependent (
    Consumable (..),
    Dupable (..),
    Movable (..),
    Ur (..),
    lseq,
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Vec.Dependent (Vec (..))
import Prelude (Eq, Show)

-- | A Peano length-indexed vector whose elements are owned linearly.
data LVec (n :: Nat) a where
    LVNil :: LVec Zero a
    LVCons :: a %1 -> LVec n a %1 -> LVec (Succ n) a

deriving instance (Eq a) => Eq (LVec n a)
deriving instance (Show a) => Show (LVec n a)

instance (Consumable a) => Consumable (LVec n a) where
    consume LVNil = ()
    consume (LVCons x xs) = lseq x (consume xs)

instance (Dupable a) => Dupable (LVec n a) where
    dup2 LVNil = (LVNil, LVNil)
    dup2 (LVCons x xs) = case dup2 x of
        (x1, x2) -> case dup2 xs of
            (xs1, xs2) -> (LVCons x1 xs1, LVCons x2 xs2)

instance (Movable a) => Movable (LVec n a) where
    move LVNil = Ur LVNil
    move (LVCons x xs) = case move x of
        Ur x' -> case move xs of
            Ur xs' -> Ur (LVCons x' xs')

instance Data.Functor (LVec n) where
    fmap = lMapVec

-- | Extract the first element of a non-empty linear vector, consuming the tail.
lHeadVec :: (Consumable a) => LVec (Succ n) a %1 -> a
lHeadVec (LVCons x xs) = lseq xs x

-- | Drop the first element of a non-empty linear vector, consuming the head.
lTailVec :: (Consumable a) => LVec (Succ n) a %1 -> LVec n a
lTailVec (LVCons x xs) = lseq x xs

-- | Split a non-empty linear vector into its head and tail without discarding anything.
lUnconsVec :: LVec (Succ n) a %1 -> (a, LVec n a)
lUnconsVec (LVCons x xs) = (x, xs)

-- | Append one linear element to the right end of a linear vector.
lSnocVec :: LVec n a %1 -> a %1 -> LVec (Succ n) a
lSnocVec LVNil y = LVCons y LVNil
lSnocVec (LVCons x xs) y = LVCons x (lSnocVec xs y)

-- | Append two linear vectors and add their length indices.
lAppendVec :: LVec m a %1 -> LVec n a %1 -> LVec (plus m n) a
lAppendVec LVNil ys = ys
lAppendVec (LVCons x xs) ys = LVCons x (lAppendVec xs ys)

-- | Map a linear function over every element while preserving length.
lMapVec :: (a %1 -> b) -> LVec n a %1 -> LVec n b
lMapVec _ LVNil = LVNil
lMapVec f (LVCons x xs) = LVCons (f x) (lMapVec f xs)

-- | Zip two equal-length linear vectors into a linear vector of linear pairs.
lZipVec :: LVec n a %1 -> LVec n b %1 -> LVec n (a, b)
lZipVec LVNil LVNil = LVNil
lZipVec (LVCons x xs) (LVCons y ys) = LVCons (x, y) (lZipVec xs ys)

-- | Unzip a linear vector of linear pairs into two equal-length linear vectors.
lUnzipVec :: LVec n (a, b) %1 -> (LVec n a, LVec n b)
lUnzipVec LVNil = (LVNil, LVNil)
lUnzipVec (LVCons (x, y) rest) = case lUnzipVec rest of
    (xs, ys) -> (LVCons x xs, LVCons y ys)

-- | Combine two equal-length linear vectors elementwise using a linear binary function.
lZipWithVec :: (a %1 -> b %1 -> c) -> LVec n a %1 -> LVec n b %1 -> LVec n c
lZipWithVec _ LVNil LVNil = LVNil
lZipWithVec f (LVCons x xs) (LVCons y ys) = LVCons (f x y) (lZipWithVec f xs ys)

-- | Reverse a linear vector while preserving its length index.
lReverseVec :: LVec n a %1 -> LVec n a
lReverseVec LVNil = LVNil
lReverseVec (LVCons x xs) = lSnocVec (lReverseVec xs) x

-- | Left fold over a linear vector threading a linear accumulator.
lFoldlVec :: (b %1 -> a %1 -> b) -> b %1 -> LVec n a %1 -> b
lFoldlVec _ acc LVNil = acc
lFoldlVec f acc (LVCons x xs) = lFoldlVec f (f acc x) xs

-- | Right fold over a linear vector.
lFoldrVec :: (a %1 -> b %1 -> b) -> b %1 -> LVec n a %1 -> b
lFoldrVec _ z LVNil = z
lFoldrVec f z (LVCons x xs) = f x (lFoldrVec f z xs)

-- | Replicate an unrestricted box @n@ times into a linear vector.
lReplicateVec :: forall a. foreach (n :: Nat) -> Ur a %1 -> LVec n (Ur a)
lReplicateVec Zero (Ur _) = LVNil
lReplicateVec (Succ n) (Ur x) = LVCons (Ur x) (lReplicateVec @a n (Ur x))

-- | Build a linear vector of length @n@ by calling a fresh-resource generator at each 'Fin' position.
lTabulateVec :: forall a. foreach (n :: Nat) -> (Fin n -> a) -> LVec n a
lTabulateVec Zero _ = LVNil
lTabulateVec (Succ n) f = LVCons (f FZ) (lTabulateVec @a n (\i -> f (FS i)))

{- | Linearly replace the element at checked position @Fin n@ and return the
evicted element alongside the updated vector. Works for non-'Consumable'
linear resources.
-}
lSwapAtVec :: Fin n -> a %1 -> LVec n a %1 -> (a, LVec n a)
lSwapAtVec FZ newVal (LVCons oldVal xs) = (oldVal, LVCons newVal xs)
lSwapAtVec (FS i) newVal (LVCons x xs) = case lSwapAtVec i newVal xs of
    (oldVal, xs') -> (oldVal, LVCons x xs')

{- | Apply a linear state-transitioning update to the element at checked
position @Fin n@, returning both the update's result and the updated vector.
-}
lModifyAtVec :: Fin n -> (a %1 -> (r, a)) %1 -> LVec n a %1 -> (r, LVec n a)
lModifyAtVec FZ f (LVCons x xs) = case f x of
    (res, x') -> (res, LVCons x' xs)
lModifyAtVec (FS i) f (LVCons x xs) = case lModifyAtVec i f xs of
    (res, xs') -> (res, LVCons x xs')

-- | Split a linear vector of length @plus k m@ into a prefix of length @k@ and suffix of length @m@.
lSplitAtVec :: forall a {m :: Nat}. foreach (k :: Nat) -> LVec (plus k m) a %1 -> (LVec k a, LVec m a)
lSplitAtVec Zero = \xs -> (LVNil, xs)
lSplitAtVec (Succ k) = \(LVCons x xs) -> case lSplitAtVec @a k xs of
    (pre, suf) -> (LVCons x pre, suf)

-- | Lift an ordinary length-indexed 'Vec' into a linear vector of t'Ur' boxes.
fromVecLVec :: Vec a n -> LVec n (Ur a)
fromVecLVec VNil = LVNil
fromVecLVec (VCons x xs) = LVCons (Ur x) (fromVecLVec xs)

-- | Consume a linear vector of 'Movable' elements and extract an unrestricted 'Vec'.
toVecLVec :: (Movable a) => LVec n a %1 -> Ur (Vec a n)
toVecLVec LVNil = Ur VNil
toVecLVec (LVCons x xs) = case move x of
    Ur x' -> case toVecLVec xs of
        Ur xs' -> Ur (VCons x' xs')
