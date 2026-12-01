{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# OPTIONS_GHC -Wno-orphans #-}

{- | Bridge between @dependent-base@ and @linear-base@: re-exports
@linear-base@'s t'Ur', 'Consumable', 'Dupable', 'Movable', and linear tuple
combinators, and supplies @linear-base@ resource instances for @dependent-base@
indexed types ('Nat', 'Fin', 'LE', '(:~:)', 'Vec').
-}
module Data.Linear.Dependent (
    -- * Re-exports from linear-base
    Ur (..),
    unur,
    lift,
    lift2,
    mapUr,
    Consumable (..),
    lseq,
    Dupable (..),
    dup,
    dup3,
    Movable (..),
    swap,
    curry,
    uncurry,
    fst,
    snd,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Tuple.Linear (curry, fst, snd, swap, uncurry)
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Unrestricted.Linear (
    Consumable (..),
    Dupable (..),
    Movable (..),
    Ur (..),
    dup,
    dup3,
    lift,
    lift2,
    lseq,
    unur,
 )
import Data.Vec.Dependent (Vec (..))

{- Note [Bridging dependent-base to linear-base]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Package @dependent-base@ stays strictly @base@-only so it can build standalone
without external dependencies. Package @dependent-linear@ depends on both
@dependent-base@ and @linear-base@ and supplies the canonical @Consumable@,
@Dupable@, and @Movable@ instances for @dependent-base@ types ('Nat', 'Fin',
'LE', '(:~:)', 'Vec') here.
-}

-- | Map an unrestricted function over the payload of a linear t'Ur' box (alias for 'lift').
mapUr :: (a -> b) -> Ur a %1 -> Ur b
mapUr = lift

instance Consumable Nat where
    consume Zero = ()
    consume (Succ n) = consume n

instance Dupable Nat where
    dup2 Zero = (Zero, Zero)
    dup2 (Succ n) = case dup2 n of
        (a, b) -> (Succ a, Succ b)

instance Movable Nat where
    move Zero = Ur Zero
    move (Succ n) = case move n of
        Ur n' -> Ur (Succ n')

instance Consumable (Fin n) where
    consume FZ = ()
    consume (FS i) = consume i

instance Dupable (Fin n) where
    dup2 FZ = (FZ, FZ)
    dup2 (FS i) = case dup2 i of
        (a, b) -> (FS a, FS b)

instance Movable (Fin n) where
    move FZ = Ur FZ
    move (FS i) = case move i of
        Ur i' -> Ur (FS i')

instance Consumable (LE m n) where
    consume LEZero = ()
    consume (LESucc le) = consume le

instance Dupable (LE m n) where
    dup2 LEZero = (LEZero, LEZero)
    dup2 (LESucc le) = case dup2 le of
        (a, b) -> (LESucc a, LESucc b)

instance Movable (LE m n) where
    move LEZero = Ur LEZero
    move (LESucc le) = case move le of
        Ur le' -> Ur (LESucc le')

instance Consumable (a :~: b) where
    consume Refl = ()

instance Dupable (a :~: b) where
    dup2 Refl = (Refl, Refl)

instance Movable (a :~: b) where
    move Refl = Ur Refl

instance (Consumable a) => Consumable (Vec a n) where
    consume VNil = ()
    consume (VCons x xs) = lseq x (consume xs)

instance (Dupable a) => Dupable (Vec a n) where
    dup2 VNil = (VNil, VNil)
    dup2 (VCons x xs) = case dup2 x of
        (x1, x2) -> case dup2 xs of
            (xs1, xs2) -> (VCons x1 xs1, VCons x2 xs2)

instance (Movable a) => Movable (Vec a n) where
    move VNil = Ur VNil
    move (VCons x xs) = case move x of
        Ur x' -> case move xs of
            Ur xs' -> Ur (VCons x' xs')
