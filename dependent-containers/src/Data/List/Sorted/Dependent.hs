{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Comparator-polymorphic sortedness proofs ('Sorted'), permutation proofs
('Perm'), certified insertion sort ('insertSortSorted', 'insertSortPerm'), and
constructive sortedness decision ('decSorted').
-}
module Data.List.Sorted.Dependent (
    -- * Sortedness and bundled sorted lists
    Sorted (..),
    SortedList,
    insertBy (..),
    insertSort (..),
    insertBySorted,
    insertSortSorted,
    insertSortedList,
    decSorted,

    -- * Inductive list permutations
    Perm (..),
    permRefl,
    permSym,
    insertByPerm,
    insertSortPerm,
) where

import Data.Decision (Dec (..), Void)
import Data.List.Sorted.Dependent.Internal (insertBy (..), insertSort (..))
import Data.Ord.Dependent (Ordering (..))
import Data.Relation.Dependent (IsTotalOrder (..), NotGT (..), OrdW (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude ()

-- | Evidence that a list is sorted in ascending order under @cmp@.
data Sorted (cmp :: a %U -> a %U -> Ordering) (xs :: [a]) where
    SNil :: Sorted cmp '[]
    SOne :: forall {a} {cmp :: a %U -> a %U -> Ordering} {x :: a}. Sorted cmp '[x]
    SCons ::
        forall {a} {cmp :: a %U -> a %U -> Ordering} {x :: a} {y :: a} {ys :: [a]}.
        NotGT (cmp x y) ->
        Sorted cmp (y : ys) ->
        Sorted cmp (x : y : ys)

-- | A runtime list paired with a proof that it is sorted under @cmp@.
type SortedList (cmp :: a %U -> a %U -> Ordering) = some (xs :: [a]) | Sorted cmp xs

-- | 'insertBy' preserves 'Sorted' for every comparator with antisymmetry.
insertBySorted ::
    forall a.
    foreach (cmp :: a -> a -> Ordering) ->
    (foreach (u :: a) -> foreach (v :: a) -> cmp u v :~: GT -> cmp v u :~: LT) ->
    foreach (x :: a) ->
    foreach (xs :: [a]) ->
    Sorted cmp xs ->
    Sorted cmp (insertBy cmp x xs)
insertBySorted cmp flipGT x xs s = case xs of
    [] -> case s of SNil -> SOne
    y : ys -> case cmp x y of
        LT -> SCons IsLT s
        EQ -> SCons IsEQ s
        GT -> case flipGT x y Refl of
            Refl -> case ys of
                [] -> SCons IsLT SOne
                z : _ -> case s of
                    SCons yz rest -> case cmp x z of
                        GT -> SCons yz (insertBySorted cmp flipGT x ys rest)
                        LT -> SCons IsLT (insertBySorted cmp flipGT x ys rest)
                        EQ -> SCons IsLT (insertBySorted cmp flipGT x ys rest)

-- | 'insertSort' always returns a list sorted by @cmp@.
insertSortSorted ::
    forall a.
    foreach (cmp :: a -> a -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (xs :: [a]) ->
    Sorted cmp (insertSort cmp xs)
insertSortSorted cmp ord xs = case xs of
    [] -> SNil
    x : rest -> case ord of
        MkIsTotalOrder _ _ fl _ ->
            insertBySorted
                cmp
                (\u v uv -> fl u v uv)
                x
                (insertSort cmp rest)
                (insertSortSorted cmp ord rest)

-- | Insert a runtime element into a bundled 'SortedList' while preserving sortedness.
insertSortedList ::
    forall a.
    foreach (cmp :: a -> a -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (x :: a) ->
    SortedList cmp ->
    SortedList cmp
insertSortedList cmp ord x (Pair xs s) = case ord of
    MkIsTotalOrder _ _ fl _ ->
        Pair (insertBy cmp x xs) (insertBySorted cmp (\u v uv -> fl u v uv) x xs s)

cmpOrdW ::
    forall {a}.
    foreach (cmp :: a -> a -> Ordering) ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    OrdW (cmp x y)
cmpOrdW cmp x y = case cmp x y of
    LT -> LTW
    EQ -> EQW
    GT -> GTW

notGtAbsurd :: NotGT GT -> Void
notGtAbsurd x = case x of {}

-- | Decide whether a runtime list is sorted under @cmp@.
decSorted ::
    forall a.
    foreach (cmp :: a -> a -> Ordering) ->
    foreach (xs :: [a]) ->
    Dec (Sorted cmp xs)
decSorted cmp xs = case xs of
    [] -> Yes SNil
    _ : [] -> Yes SOne
    x : y : ys -> case cmpOrdW cmp x y of
        GTW -> No (\case SCons notGt _ -> notGtAbsurd notGt)
        LTW -> case decSorted cmp (y : ys) of
            Yes rest -> Yes (SCons IsLT rest)
            No notRest -> No (\case SCons _ rest -> notRest rest)
        EQW -> case decSorted cmp (y : ys) of
            Yes rest -> Yes (SCons IsEQ rest)
            No notRest -> No (\case SCons _ rest -> notRest rest)

-- | Inductive witness that two lists are permutations of each other.
data Perm (xs :: [a]) (ys :: [a]) where
    PermNil :: Perm '[] '[]
    PermSkip :: forall {a} {x :: a} {xs :: [a]} {ys :: [a]}. Perm xs ys -> Perm (x : xs) (x : ys)
    PermSwap :: forall {a} {x :: a} {y :: a} {xs :: [a]}. Perm (x : y : xs) (y : x : xs)
    PermTrans :: forall {a} {xs :: [a]} {ys :: [a]} {zs :: [a]}. Perm xs ys -> Perm ys zs -> Perm xs zs

-- | Reflexivity of 'Perm'.
permRefl :: forall a. foreach (xs :: [a]) -> Perm xs xs
permRefl [] = PermNil
permRefl (_ : xs) = PermSkip (permRefl xs)

-- | Symmetry of 'Perm'.
permSym :: forall {a} {xs :: [a]} {ys :: [a]}. Perm xs ys -> Perm ys xs
permSym PermNil = PermNil
permSym (PermSkip p) = PermSkip (permSym p)
permSym PermSwap = PermSwap
permSym (PermTrans p q) = PermTrans (permSym q) (permSym p)

-- | Inserting @x@ into @xs@ via 'insertBy' produces a permutation of @x : xs@.
insertByPerm ::
    forall a.
    foreach (cmp :: a -> a -> Ordering) ->
    foreach (x :: a) ->
    foreach (xs :: [a]) ->
    Perm (x : xs) (insertBy cmp x xs)
insertByPerm cmp x xs = case xs of
    [] -> PermSkip PermNil
    y : ys -> case cmp x y of
        LT -> permRefl (x : y : ys)
        EQ -> permRefl (x : y : ys)
        GT -> PermTrans PermSwap (PermSkip (insertByPerm cmp x ys))

-- | 'insertSort' always returns a permutation of its input list.
insertSortPerm ::
    forall a.
    foreach (cmp :: a -> a -> Ordering) ->
    foreach (xs :: [a]) ->
    Perm xs (insertSort cmp xs)
insertSortPerm cmp xs = case xs of
    [] -> PermNil
    x : rest ->
        PermTrans
            (PermSkip (insertSortPerm cmp rest))
            (insertByPerm cmp x (insertSort cmp rest))
