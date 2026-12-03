{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

{- | Lazy streams and finite observations. A producer may fail to supply a
cell or an element. The compiler's ordinary totality verdicts apply to finite
inputs. They do not certify an infinite stream or bisimulation.
-}
module Data.Stream.Dependent (
    Stream,
    headS (..),
    tailS (..),
    takeS (..),
    nthS (..),
    unfoldS,
    repeatS,
    iterateS,
    mapS,
    zipWithS,

    -- * Finite observation laws
    takeSZero,
    takeSSucc,
    nthSZero,
    nthSSucc,

    -- * Bisimulation
    Bisim (..),
    bisimRefl,
    bisimTake,
    bisimNth,
) where

import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (cong2, (:~:) (Refl))
import Prelude ()

-- | A stream with a lazy element and a lazy tail.
data Stream a = Stream a (Stream a)

-- | Observe the first element.
headS :: Stream a -> a
headS (Stream x _) = x

-- | Drop the first cell without forcing its element.
tailS :: Stream a -> Stream a
tailS (Stream _ xs) = xs

-- | Take a finite prefix. The list spine depends only on the length.
takeS :: Nat -> Stream a -> [a]
takeS Zero _ = []
takeS (Succ n) xs = headS xs : takeS n (tailS xs)

-- | Observe the element at a zero-based position.
nthS :: Nat -> Stream a -> a
nthS Zero xs = headS xs
nthS (Succ n) xs = nthS n (tailS xs)

-- | Use each step to supply an element and the next state.
unfoldS :: (s -> (a, s)) -> s -> Stream a
unfoldS step s = case step s of
    (x, next) -> Stream x (unfoldS step next)

-- | Repeat an element.
repeatS :: a -> Stream a
repeatS x = Stream x (repeatS x)

-- | Start at an element and apply the step between cells.
iterateS :: (a -> a) -> a -> Stream a
iterateS step x = Stream x (iterateS step (step x))

-- | Apply a function to each element.
mapS :: (a -> b) -> Stream a -> Stream b
mapS f (Stream x xs) = Stream (f x) (mapS f xs)

-- | Combine corresponding elements from two streams.
zipWithS :: (a -> b -> c) -> Stream a -> Stream b -> Stream c
zipWithS f (Stream x xs) (Stream y ys) = Stream (f x y) (zipWithS f xs ys)

-- | The zero-length prefix is empty.
takeSZero :: forall {a} (xs :: Stream a). takeS Zero xs :~: '[]
takeSZero = Refl

-- | A successor-length prefix starts with the head, then takes a tail prefix.
takeSSucc ::
    forall {a} (n :: Nat) (xs :: Stream a).
    takeS (Succ n) xs :~: (headS xs ': takeS n (tailS xs))
takeSSucc = Refl

-- | The element at zero is the head.
nthSZero :: forall {a} (xs :: Stream a). nthS Zero xs :~: headS xs
nthSZero = Refl

-- | A successor position is the preceding position in the tail.
nthSSucc :: forall {a} (n :: Nat) (xs :: Stream a). nthS (Succ n) xs :~: nthS n (tailS xs)
nthSSucc = Refl

-- | Evidence that two streams have equal heads and related tails.
data Bisim (xs :: Stream a) (ys :: Stream a) where
    Bisim ::
        headS xs :~: headS ys -> Bisim (tailS xs) (tailS ys) -> Bisim xs ys

-- | Relate a stream to itself. Each step supplies one reflexive equality.
bisimRefl :: forall {a} (xs :: Stream a). Bisim xs xs
bisimRefl = Bisim Refl (bisimRefl @(tailS xs))

-- | A bisimulation supplies equality of prefixes of any finite length.
bisimTake ::
    forall {a} {xs :: Stream a} {ys :: Stream a}.
    foreach (n :: Nat) -> Bisim xs ys -> takeS n xs :~: takeS n ys
bisimTake Zero _ = Refl
bisimTake (Succ n) (Bisim heads tails) = cong2 (:) heads (bisimTake n tails)

-- | A bisimulation supplies equality at any finite position.
bisimNth ::
    forall {a} {xs :: Stream a} {ys :: Stream a}.
    foreach (n :: Nat) -> Bisim xs ys -> nthS n xs :~: nthS n ys
bisimNth Zero (Bisim heads _) = heads
bisimNth (Succ n) (Bisim _ tails) = bisimNth n tails
