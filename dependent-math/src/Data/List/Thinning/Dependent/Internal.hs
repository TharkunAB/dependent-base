{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
-- Required at -O2: SpecConstr rewrites 'thickFin' via SC:thickFin0 when
-- rewrite rules are enabled, dropping its source-equation table.
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

{- | Certified de Bruijn shifting ('shiftVar'), thickening ('thick'), bounded
'Fin' coface/thickening ('shiftFinAt', 'thickFin'), and order-preserving
injections ('Thin') in the simplex category.
-}
module Data.List.Thinning.Dependent.Internal (
    -- * Natural-number shifting and thickening
    maybeSucc (..),
    maybeFS (..),
    shiftVar (..),
    thick (..),

    -- * Bounded Fin shifting and thickening
    shiftFinAt (..),
    thickFin (..),

    -- * Order-preserving injections (thinnings)
    Thin (..),
    compThin (..),
    thinFin (..),
) where

import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import Prelude (Maybe (..))

-- | Map 'Succ' over @Maybe Nat@ using first-order pattern matching.
maybeSucc :: Maybe Nat -> Maybe Nat
maybeSucc Nothing = Nothing
maybeSucc (Just n) = Just (Succ n)

-- | Map 'FS' over @Maybe (Fin n)@ using first-order pattern matching.
maybeFS :: forall {n :: Nat}. Maybe (Fin n) -> Maybe (Fin (Succ n))
maybeFS Nothing = Nothing
maybeFS (Just i) = Just (FS i)

{- | Coface map on Peano naturals: increment every index @i >= c@ by one and
leave every index @i < c@ unchanged.
-}
shiftVar :: Nat -> Nat -> Nat
shiftVar Zero n = Succ n
shiftVar (Succ _) Zero = Zero
shiftVar (Succ c) (Succ n) = Succ (shiftVar c n)

{- | Partial inverse (thickening) to 'shiftVar' at cutoff @c@: returns 'Nothing'
when @i == c@, @Just i@ when @i < c@, and @Just (i - 1)@ when @i > c@.
-}
thick :: Nat -> Nat -> Maybe Nat
thick Zero Zero = Nothing
thick Zero (Succ n) = Just n
thick (Succ _) Zero = Just Zero
thick (Succ c) (Succ n) = maybeSucc (thick c n)

{- | Elementary coface injection on bounded positions: inserts a gap at cutoff
@c :: Fin (Succ n)@, mapping @Fin n@ monotonically into @Fin (Succ n)@.
-}
shiftFinAt :: forall {n :: Nat}. Fin (Succ n) -> Fin n -> Fin (Succ n)
shiftFinAt FZ i = FS i
shiftFinAt (FS _) FZ = FZ
shiftFinAt (FS c) (FS i) = FS (shiftFinAt c i)

{- | Partial inverse (McBride thickening) to 'shiftFinAt' on bounded positions:
returns 'Nothing' when @i == c@, otherwise lowers @i@ into @Fin n@.
-}
thickFin :: forall {n :: Nat}. Fin (Succ n) -> Fin (Succ n) -> Maybe (Fin n)
thickFin FZ FZ = Nothing
thickFin FZ (FS i) = Just i
thickFin (FS c) FZ = case c of
    FZ -> Just FZ
    FS _ -> Just FZ
thickFin (FS c) (FS i) = case c of
    FZ -> maybeFS (thickFin FZ i)
    FS c' -> maybeFS (thickFin (FS c') i)

-- | Order-preserving injection from @Fin m@ into @Fin n@ (a morphism in Delta_+).
data Thin (m :: Nat) (n :: Nat) where
    TNil :: Thin Zero Zero
    TKeep :: forall {m :: Nat} {n :: Nat}. Thin m n -> Thin (Succ m) (Succ n)
    TDrop :: forall {m :: Nat} {n :: Nat}. Thin m n -> Thin m (Succ n)

-- | Compose two order-preserving injections.
compThin :: forall {k :: Nat} {m :: Nat} {n :: Nat}. Thin m n -> Thin k m -> Thin k n
compThin TNil TNil = TNil
compThin (TDrop th1) th2 = TDrop (compThin th1 th2)
compThin (TKeep th1) (TDrop th2) = TDrop (compThin th1 th2)
compThin (TKeep th1) (TKeep th2) = TKeep (compThin th1 th2)

-- | Apply an order-preserving injection to a bounded position.
thinFin :: forall {m :: Nat} {n :: Nat}. Thin m n -> Fin m -> Fin n
thinFin TNil i = case i of {}
thinFin (TDrop th) i = FS (thinFin th i)
thinFin (TKeep _) FZ = FZ
thinFin (TKeep th) (FS i) = FS (thinFin th i)
