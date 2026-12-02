{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fno-enable-rewrite-rules #-}

{- | Certified operations for 'Thin'-indexed vector environments ('selectVec')
and scoped simultaneous substitutions ('Sub', 'lookupSub', 'selectSub', 'mapSub',
'shiftFinSub', 'renToSub', 'compFinSub').
-}
module Data.List.Env.Dependent.Internal (
    -- * Thinning-indexed vector environments
    selectVec (..),

    -- * Scoped simultaneous substitutions
    Sub (..),
    lookupSub (..),
    selectSub (..),
    mapSub (..),

    -- * Variable-renaming substitutions
    shiftFinSub (..),
    renToSub (..),
    compFinSub (..),
) where

import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.List.Thinning.Dependent.Internal (Thin (..))
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))
import Prelude ()

-- | Project an @n@-element environment vector along an order-preserving thinning @Thin m n@.
selectVec :: forall {a} {m :: Nat} {n :: Nat}. Thin m n -> Vec a n -> Vec a m
selectVec TNil VNil = VNil
selectVec (TDrop th) (VCons _ xs) = selectVec th xs
selectVec (TKeep th) (VCons x xs) = VCons x (selectVec th xs)

{- | Simultaneous substitution mapping @m@ variables in source scope @Fin m@
to terms of type @t n@ in target scope @n@.
-}
data Sub (t :: Nat -> Type) (m :: Nat) (n :: Nat) where
    SNil :: forall {t :: Nat -> Type} {n :: Nat}. Sub t Zero n
    SCons ::
        forall {t :: Nat -> Type} {m :: Nat} {n :: Nat}.
        t n ->
        Sub t m n ->
        Sub t (Succ m) n

-- | Look up the target term assigned to variable @i :: Fin m@ in a substitution.
lookupSub :: forall {t :: Nat -> Type} {m :: Nat} {n :: Nat}. Fin m -> Sub t m n -> t n
lookupSub FZ (SCons x _) = x
lookupSub (FS i) (SCons _ rest) = lookupSub i rest

-- | Pre-compose a substitution @Sub t m n@ with an order-preserving thinning @Thin k m@.
selectSub ::
    forall {t :: Nat -> Type} {k :: Nat} {m :: Nat} {n :: Nat}.
    Thin k m ->
    Sub t m n ->
    Sub t k n
selectSub TNil SNil = SNil
selectSub (TDrop th) (SCons _ rest) = selectSub th rest
selectSub (TKeep th) (SCons x rest) = SCons x (selectSub th rest)

-- | Map a function over every target term stored in a substitution.
mapSub ::
    forall {t :: Nat -> Type} {u :: Nat -> Type} {m :: Nat} {n :: Nat} {k :: Nat}.
    (t n -> u k) ->
    Sub t m n ->
    Sub u m k
mapSub _ SNil = SNil
mapSub f (SCons x rest) = SCons (f x) (mapSub f rest)

-- | Shift every variable target in a 'Fin' substitution up by one scope ('FS').
shiftFinSub :: forall {m :: Nat} {n :: Nat}. Sub Fin m n -> Sub Fin m (Succ n)
shiftFinSub SNil = SNil
shiftFinSub (SCons x rest) = SCons (FS x) (shiftFinSub rest)

-- | Embed an order-preserving thinning @Thin m n@ as a variable substitution @Sub Fin m n@.
renToSub :: forall {m :: Nat} {n :: Nat}. Thin m n -> Sub Fin m n
renToSub TNil = SNil
renToSub (TDrop th) = shiftFinSub (renToSub th)
renToSub (TKeep th) = SCons FZ (shiftFinSub (renToSub th))

-- | Compose two variable substitutions: @compFinSub s1 s2@ applies @s2@ then @s1@.
compFinSub ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    Sub Fin m n ->
    Sub Fin k m ->
    Sub Fin k n
compFinSub _ SNil = SNil
compFinSub sub1 (SCons i rest) = SCons (lookupSub i sub1) (compFinSub sub1 rest)
