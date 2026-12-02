{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Intrinsically bound-indexed binary search trees ('BST') paired with a
promotable functional model ('PlainBST') and verified lookup specifications.
-}
module Data.Tree.BST.Dependent (
    -- * Extended bounds
    Ext (..),
    cmpExt (..),

    -- * Bound-indexed binary search trees
    BST (..),
    emptyBST,
    singletonBST,
    nullBST,
    sizeBST,
    lookupBST,
    insertBST,
    mapBST,
    toAscListBST,
    toPlainBST,

    -- * Promotable functional model and verified lookup laws
    PlainBST (..),
    lookupPlain (..),
    insertPlain (..),
    sizePlain (..),
    mapPlain (..),
    toAscListPlain (..),
    lookupPlainEmpty,
    lookupPlainInsertSame,
    lookupPlainInsertOther,
) where

import Data.Decision (Not, absurd)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Ord.Dependent (Ordering (..))
import Data.Relation.Dependent (IsTotalOrder (..), OrdW (..))
import Data.Tree.BST.Dependent.Internal (
    Ext (..),
    PlainBST (..),
    cmpExt (..),
    insertPlain (..),
    lookupPlain (..),
    mapPlain (..),
    sizePlain (..),
    toAscListPlain (..),
 )
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Bool (..), Maybe (..))

{- Note [Bound-indexed BST and promotable model]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Constructor 'Node' binds each node key with @foreach (k0 :: k)@ and stores
zero-bit equality constraints @(cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>@
after the retained key binder. Every 'BST' value enforces the global binary
search tree invariant in its type while keeping the exact 4-word node layout
@(k0, v, l, r)@ of 'PlainBST' at runtime.

Because constructors with retained @foreach@ fields cannot yet be promoted to
type indices (known limitation L1), 'PlainBST' provides the matching pure
algebraic model together with certified 'lookupPlain' and 'insertPlain' and
propositional lookup laws ('lookupPlainEmpty', 'lookupPlainInsertSame',
'lookupPlainInsertOther').
-}

-- | Binary search tree whose keys lie strictly between bounds @lo@ and @hi@.
data BST (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) (hi :: Ext k) (v :: Type) where
    Leaf :: BST cmp lo hi v
    Node ::
        foreach (k0 :: k) ->
        (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
        v ->
        !(BST cmp lo (Key k0) v) ->
        !(BST cmp (Key k0) hi v) ->
        BST cmp lo hi v

-- | The empty bounded binary search tree.
emptyBST :: forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}. BST cmp lo hi v
emptyBST = Leaf

-- | Construct a single-entry bounded binary search tree.
singletonBST ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}.
    foreach (k0 :: k) ->
    (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
    v ->
    BST cmp lo hi v
singletonBST k0 val = Node k0 val Leaf Leaf

-- | Test whether a bounded binary search tree is empty.
nullBST :: forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}. BST cmp lo hi v -> Bool
nullBST Leaf = True
nullBST (Node _ _ _ _) = False

-- | Count the entries of a bounded binary search tree.
sizeBST :: forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}. BST cmp lo hi v -> Nat
sizeBST Leaf = Zero
sizeBST (Node _ _ l r) = Succ (plus (sizeBST l) (sizeBST r))

-- | Look up key @q@ in a bounded binary search tree.
lookupBST ::
    forall {k} {lo :: Ext k} {hi :: Ext k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    BST cmp lo hi v ->
    Maybe v
lookupBST cmp q t = case t of
    Leaf -> Nothing
    Node k0 v l r -> case cmp q k0 of
        LT -> lookupBST cmp q l
        EQ -> Just v
        GT -> lookupBST cmp q r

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

-- | Insert or update @(q, val)@ in a bounded 'BST', preserving the @(lo, hi)@ bounds.
insertBST ::
    forall {k} {lo :: Ext k} {hi :: Ext k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (q :: k) ->
    (cmpExt cmp lo (Key q) ~ LT, cmpExt cmp (Key q) hi ~ LT) =>
    v ->
    BST cmp lo hi v ->
    BST cmp lo hi v
insertBST cmp ord q val t = case t of
    Leaf -> Node q val Leaf Leaf
    Node k0 v0 l r -> case cmpOrdW cmp q k0 of
        LTW -> Node k0 v0 (insertBST cmp ord q val l) r
        EQW -> Node k0 val l r
        GTW -> case ord of
            MkIsTotalOrder _ _ fl _ -> case fl q k0 (Refl :: cmp q k0 :~: GT) of
                Refl -> Node k0 v0 l (insertBST cmp ord q val r)

-- | Map a function over every value stored in a 'BST' without changing its keys or bounds.
mapBST ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v} {w}.
    (v -> w) ->
    BST cmp lo hi v ->
    BST cmp lo hi w
mapBST _ Leaf = Leaf
mapBST f (Node k0 v l r) = Node k0 (f v) (mapBST f l) (mapBST f r)

-- | Collect the key-value pairs of a 'BST' in ascending key order in linear time.
toAscListBST ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}.
    BST cmp lo hi v ->
    [(k, v)]
toAscListBST t = go t []
  where
    go :: forall {lo0 :: Ext k} {hi0 :: Ext k}. BST cmp lo0 hi0 v -> [(k, v)] -> [(k, v)]
    go Leaf rest = rest
    go (Node k0 v l r) rest = go l ((k0, v) : go r rest)

-- | Erase the bound proofs of a 'BST' to obtain its 'PlainBST' functional model.
toPlainBST ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}.
    BST cmp lo hi v ->
    PlainBST k v
toPlainBST Leaf = PLeaf
toPlainBST (Node k0 v l r) = PNode k0 v (toPlainBST l) (toPlainBST r)

-- | Looking up any key in an empty 'PlainBST' returns 'Nothing'.
lookupPlainEmpty ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (q :: k) ->
    lookupPlain cmp q (PLeaf :: PlainBST k v) :~: Nothing
lookupPlainEmpty _ _ = Refl

-- | Looking up a key immediately after inserting it returns the inserted value.
lookupPlainInsertSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (q :: k) ->
    foreach (val :: v) ->
    foreach (t :: PlainBST k v) ->
    lookupPlain cmp q (insertPlain cmp q val t) :~: Just val
lookupPlainInsertSame cmp ord q val t = case t of
    PLeaf -> case ord of
        MkIsTotalOrder refl _ _ _ -> case refl q of
            Refl -> Refl
    PNode k0 _ l r -> case cmp q k0 of
        LT -> lookupPlainInsertSame cmp ord q val l
        EQ -> Refl
        GT -> lookupPlainInsertSame cmp ord q val r

-- | Inserting a distinct key @k1@ leaves lookups for @q@ unchanged.
lookupPlainInsertOther ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (q :: k) ->
    foreach (k1 :: k) ->
    Not (cmp q k1 :~: EQ) ->
    foreach (val :: v) ->
    foreach (t :: PlainBST k v) ->
    lookupPlain cmp q (insertPlain cmp k1 val t) :~: lookupPlain cmp q t
lookupPlainInsertOther cmp ord q k1 neq val t = case t of
    PLeaf -> case cmp q k1 of
        LT -> Refl
        EQ -> absurd (neq Refl)
        GT -> Refl
    PNode k0 _ l r -> case cmp k1 k0 of
        LT -> case cmp q k0 of
            LT -> lookupPlainInsertOther cmp ord q k1 neq val l
            EQ -> Refl
            GT -> Refl
        EQ -> case cmp q k0 of
            LT -> Refl
            EQ -> case ord of
                MkIsTotalOrder _ eq _ _ ->
                    case eq k1 k0 Refl of
                        Refl -> absurd (neq Refl)
            GT -> Refl
        GT -> case cmp q k0 of
            LT -> Refl
            EQ -> Refl
            GT -> lookupPlainInsertOther cmp ord q k1 neq val r
