{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Intrinsically bound-indexed and height-balanced AVL trees ('AVL') and
height-erased balanced maps ('AVLMap'). Every 'AVL' node enforces both the
global binary search tree ordering invariant @(lo, hi)@ and the strict AVL
height-balance invariant @|hL - hR| <= 1@ in its type, with zero-bit equality
proofs and a single-object node layout.
-}
module Data.Tree.AVL.Dependent (
    -- * Balance factor and height-indexed AVL trees
    Balance (..),
    AVL (..),
    InsertAVL (..),
    cmpExtTrans,
    emptyAVL,
    singletonAVL,
    nullAVL,
    sizeAVL,
    heightAVL,
    lookupAVL,
    insertAVL,
    mapAVL,
    toAscListAVL,

    -- * Height-erased balanced map wrapper
    AVLMap (..),
    emptyAVLMap,
    singletonAVLMap,
    nullAVLMap,
    sizeAVLMap,
    heightAVLMap,
    lookupAVLMap,
    memberAVLMap,
    insertAVLMap,
    fromListAVLMap,
    toAscListAVLMap,
    mapAVLMap,
) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Ord.Dependent (Ordering (..))
import Data.Relation.Dependent (IsTotalOrder (..), OrdW (..))
import Data.Tree.BST.Dependent (Ext (..), cmpExt (..))
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Bool (..), Maybe (..))

{- Note [Joint ordering and height-balance invariant in AVL]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Constructor 'ANode' places @foreach (k0 :: k) ->@ before the existential
child heights @forall (hl :: Nat) (hr :: Nat).@ and zero-bit bound equality
constraints @(cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>@.
This packs each internal AVL node into a single heap object of 5 payload
words @(k0, bal, v, l, r)@ with zero heap words spent on ordering proofs.

Rebalancing performs all four AVL rotations (LL, LR, RL, RR) while proving
both height restoration and transitive bound preservation via 'cmpExtTrans'.
Passing @foreach (lo :: Ext k)@ and @foreach (hi :: Ext k)@ into 'insertAVL'
and the rotation helpers provides the retained key arguments required by
'IsTotalOrder' transitivity without storing redundant bounds in tree nodes.
-}

-- | Height-balance witness relating child heights @hl@ and @hr@ to parent height @h@.
data Balance (hl :: Nat) (hr :: Nat) (h :: Nat) where
    BalL :: forall {n :: Nat}. Balance (Succ n) n (Succ (Succ n))
    BalE :: forall {n :: Nat}. Balance n n (Succ n)
    BalR :: forall {n :: Nat}. Balance n (Succ n) (Succ (Succ n))

-- | Bound-indexed and height-balanced AVL tree.
data AVL (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) (hi :: Ext k) (h :: Nat) (v :: Type) where
    ALeaf :: AVL cmp lo hi Zero v
    ANode ::
        foreach (k0 :: k) ->
        forall (hl :: Nat) (hr :: Nat).
        (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
        !(Balance hl hr h) ->
        v ->
        !(AVL cmp lo (Key k0) hl v) ->
        !(AVL cmp (Key k0) hi hr v) ->
        AVL cmp lo hi h v

-- | Result of inserting into an AVL tree of height @h@: either unchanged height or @Succ h@.
data InsertAVL (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) (hi :: Ext k) (h :: Nat) (v :: Type) where
    SameH :: !(AVL cmp lo hi h v) -> InsertAVL cmp lo hi h v
    GrowH :: !(AVL cmp lo hi (Succ h) v) -> InsertAVL cmp lo hi h v

-- | Transitivity of strict 'LT' on lifted extended bounds 'cmpExt'.
cmpExtTrans ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (x :: Ext k) ->
    foreach (y :: Ext k) ->
    foreach (z :: Ext k) ->
    cmpExt cmp x y :~: LT ->
    cmpExt cmp y z :~: LT ->
    cmpExt cmp x z :~: LT
cmpExtTrans _ ord x y z xy yz = case x of
    NegInf -> case z of
        NegInf -> case y of
            NegInf -> case xy of {}
            Key _ -> case yz of {}
            PosInf -> case yz of {}
        Key _ -> Refl
        PosInf -> Refl
    Key a -> case y of
        NegInf -> case xy of {}
        PosInf -> case z of
            NegInf -> case yz of {}
            Key _ -> case yz of {}
            PosInf -> case yz of {}
        Key b -> case z of
            NegInf -> case yz of {}
            PosInf -> Refl
            Key c -> case ord of
                MkIsTotalOrder _ _ _ tr -> tr a b c xy yz
    PosInf -> case y of
        NegInf -> case xy of {}
        Key _ -> case xy of {}
        PosInf -> case xy of {}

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

-- | The empty AVL tree of height 'Zero'.
emptyAVL :: forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}. AVL cmp lo hi Zero v
emptyAVL = ALeaf

-- | Construct a single-entry AVL tree of height @Succ Zero@.
singletonAVL ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}.
    foreach (k0 :: k) ->
    (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
    v ->
    AVL cmp lo hi (Succ Zero) v
singletonAVL k0 val = ANode k0 BalE val ALeaf ALeaf

-- | Test whether an AVL tree is empty.
nullAVL ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {h :: Nat} {v}.
    AVL cmp lo hi h v ->
    Bool
nullAVL ALeaf = True
nullAVL (ANode _ _ _ _ _) = False

-- | Count the entries stored in an AVL tree.
sizeAVL ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {h :: Nat} {v}.
    AVL cmp lo hi h v ->
    Nat
sizeAVL ALeaf = Zero
sizeAVL (ANode _ _ _ l r) = Succ (plus (sizeAVL l) (sizeAVL r))

-- | Compute the height of an AVL tree.
heightAVL ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {h :: Nat} {v}.
    AVL cmp lo hi h v ->
    Nat
heightAVL ALeaf = Zero
heightAVL (ANode _ bal _ l r) = case bal of
    BalL -> Succ (heightAVL l)
    BalE -> Succ (heightAVL l)
    BalR -> Succ (heightAVL r)

-- | Look up key @q@ in an AVL tree.
lookupAVL ::
    forall {k} {lo :: Ext k} {hi :: Ext k} {h :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    AVL cmp lo hi h v ->
    Maybe v
lookupAVL cmp q t = case t of
    ALeaf -> Nothing
    ANode k0 _ v l r -> case cmp q k0 of
        LT -> lookupAVL cmp q l
        EQ -> Just v
        GT -> lookupAVL cmp q r

-- | Rebalance a left-heavy node whose left child grew from @Succ n@ to @Succ (Succ n)@.
rotRight ::
    forall {k} {n :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    foreach (hi :: Ext k) ->
    foreach (k0 :: k) ->
    (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
    v ->
    AVL cmp lo (Key k0) (Succ (Succ n)) v ->
    AVL cmp (Key k0) hi n v ->
    InsertAVL cmp lo hi (Succ (Succ n)) v
rotRight cmp ord lo hi k0 v0 l r = case l of
    ANode kl balL vl ll lr ->
        case cmpExtTrans cmp ord (Key kl) (Key k0) hi Refl Refl of
            Refl -> case balL of
                BalL ->
                    SameH (ANode kl BalE vl ll (ANode k0 BalE v0 lr r))
                BalE ->
                    GrowH (ANode kl BalR vl ll (ANode k0 BalL v0 lr r))
                BalR -> case lr of
                    ANode km balM vm ml mr ->
                        case cmpExtTrans cmp ord lo (Key kl) (Key km) Refl Refl of
                            Refl -> case cmpExtTrans cmp ord (Key km) (Key k0) hi Refl Refl of
                                Refl -> case balM of
                                    BalE ->
                                        SameH
                                            ( ANode
                                                km
                                                BalE
                                                vm
                                                (ANode kl BalE vl ll ml)
                                                (ANode k0 BalE v0 mr r)
                                            )
                                    BalL ->
                                        SameH
                                            ( ANode
                                                km
                                                BalE
                                                vm
                                                (ANode kl BalE vl ll ml)
                                                (ANode k0 BalR v0 mr r)
                                            )
                                    BalR ->
                                        SameH
                                            ( ANode
                                                km
                                                BalE
                                                vm
                                                (ANode kl BalL vl ll ml)
                                                (ANode k0 BalE v0 mr r)
                                            )

-- | Rebalance a right-heavy node whose right child grew from @Succ n@ to @Succ (Succ n)@.
rotLeft ::
    forall {k} {n :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    foreach (hi :: Ext k) ->
    foreach (k0 :: k) ->
    (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
    v ->
    AVL cmp lo (Key k0) n v ->
    AVL cmp (Key k0) hi (Succ (Succ n)) v ->
    InsertAVL cmp lo hi (Succ (Succ n)) v
rotLeft cmp ord lo hi k0 v0 l r = case r of
    ANode kr balR vr rl rr ->
        case cmpExtTrans cmp ord lo (Key k0) (Key kr) Refl Refl of
            Refl -> case balR of
                BalR ->
                    SameH (ANode kr BalE vr (ANode k0 BalE v0 l rl) rr)
                BalE ->
                    GrowH (ANode kr BalL vr (ANode k0 BalR v0 l rl) rr)
                BalL -> case rl of
                    ANode km balM vm ml mr ->
                        case cmpExtTrans cmp ord lo (Key k0) (Key km) Refl Refl of
                            Refl -> case cmpExtTrans cmp ord (Key km) (Key kr) hi Refl Refl of
                                Refl -> case balM of
                                    BalE ->
                                        SameH
                                            ( ANode
                                                km
                                                BalE
                                                vm
                                                (ANode k0 BalE v0 l ml)
                                                (ANode kr BalE vr mr rr)
                                            )
                                    BalL ->
                                        SameH
                                            ( ANode
                                                km
                                                BalE
                                                vm
                                                (ANode k0 BalE v0 l ml)
                                                (ANode kr BalR vr mr rr)
                                            )
                                    BalR ->
                                        SameH
                                            ( ANode
                                                km
                                                BalE
                                                vm
                                                (ANode k0 BalL v0 l ml)
                                                (ANode kr BalE vr mr rr)
                                            )

-- | Insert or update @(q, val)@ in an AVL tree while preserving both bounds and height balance.
insertAVL ::
    forall {k} {h :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    foreach (hi :: Ext k) ->
    foreach (q :: k) ->
    (cmpExt cmp lo (Key q) ~ LT, cmpExt cmp (Key q) hi ~ LT) =>
    v ->
    AVL cmp lo hi h v ->
    InsertAVL cmp lo hi h v
insertAVL cmp ord lo hi q val t = case t of
    ALeaf -> GrowH (ANode q BalE val ALeaf ALeaf)
    ANode k0 bal v0 l r -> case cmpOrdW cmp q k0 of
        EQW -> SameH (ANode k0 bal val l r)
        LTW -> case insertAVL cmp ord lo (Key k0) q val l of
            SameH l' -> SameH (ANode k0 bal v0 l' r)
            GrowH l' -> case bal of
                BalR -> SameH (ANode k0 BalE v0 l' r)
                BalE -> GrowH (ANode k0 BalL v0 l' r)
                BalL -> rotRight cmp ord lo hi k0 v0 l' r
        GTW -> case ord of
            MkIsTotalOrder _ _ fl _ ->
                case fl q k0 (Refl :: cmp q k0 :~: GT) of
                    Refl -> case insertAVL cmp ord (Key k0) hi q val r of
                        SameH r' -> SameH (ANode k0 bal v0 l r')
                        GrowH r' -> case bal of
                            BalL -> SameH (ANode k0 BalE v0 l r')
                            BalE -> GrowH (ANode k0 BalR v0 l r')
                            BalR -> rotLeft cmp ord lo hi k0 v0 l r'

-- | Map a function over every value stored in an AVL tree without changing keys, bounds, or height.
mapAVL ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {h :: Nat} {v} {w}.
    (v -> w) ->
    AVL cmp lo hi h v ->
    AVL cmp lo hi h w
mapAVL _ ALeaf = ALeaf
mapAVL f (ANode k0 bal v l r) =
    ANode k0 bal (f v) (mapAVL f l) (mapAVL f r)

-- | Collect the key-value entries of an AVL tree in ascending key order in linear time.
toAscListAVL ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {h :: Nat} {v}.
    AVL cmp lo hi h v ->
    [(k, v)]
toAscListAVL t = go t []
  where
    go :: forall {lo0 :: Ext k} {hi0 :: Ext k} {h0 :: Nat}. AVL cmp lo0 hi0 h0 v -> [(k, v)] -> [(k, v)]
    go ALeaf rest = rest
    go (ANode k0 _ v l r) rest = go l ((k0, v) : go r rest)

-- | Height-erased ordered map backed by an intrinsically balanced 'AVL' tree.
data AVLMap (cmp :: k %U -> k %U -> Ordering) (v :: Type) where
    MkAVLMap ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {h :: Nat} {v}.
        AVL cmp NegInf PosInf h v ->
        AVLMap cmp v

-- | The empty balanced map.
emptyAVLMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. AVLMap cmp v
emptyAVLMap = MkAVLMap emptyAVL

-- | Construct a singleton balanced map.
singletonAVLMap ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {v}.
    foreach (k0 :: k) ->
    v ->
    AVLMap cmp v
singletonAVLMap k0 val = MkAVLMap (singletonAVL k0 val)

-- | Test whether a balanced map is empty.
nullAVLMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. AVLMap cmp v -> Bool
nullAVLMap (MkAVLMap t) = nullAVL t

-- | Count the entries stored in a balanced map.
sizeAVLMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. AVLMap cmp v -> Nat
sizeAVLMap (MkAVLMap t) = sizeAVL t

-- | Return the tree height of a balanced map.
heightAVLMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. AVLMap cmp v -> Nat
heightAVLMap (MkAVLMap t) = heightAVL t

-- | Look up key @q@ in a balanced map.
lookupAVLMap ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    AVLMap cmp v ->
    Maybe v
lookupAVLMap cmp q (MkAVLMap t) = lookupAVL cmp q t

-- | Test whether key @q@ belongs to a balanced map.
memberAVLMap ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    AVLMap cmp v ->
    Bool
memberAVLMap cmp q m = case lookupAVLMap cmp q m of
    Nothing -> False
    Just _ -> True

-- | Insert or update @(q, val)@ in a balanced map.
insertAVLMap ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (q :: k) ->
    v ->
    AVLMap cmp v ->
    AVLMap cmp v
insertAVLMap cmp ord q val (MkAVLMap t) =
    case insertAVL cmp ord NegInf PosInf q val t of
        SameH t' -> MkAVLMap t'
        GrowH t' -> MkAVLMap t'

-- | Build a balanced map from a list of key-value pairs; later duplicates overwrite earlier ones.
fromListAVLMap ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    [(k, v)] ->
    AVLMap cmp v
fromListAVLMap cmp ord = go emptyAVLMap
  where
    go :: AVLMap cmp v -> [(k, v)] -> AVLMap cmp v
    go acc [] = acc
    go acc ((k0, val) : rest) = go (insertAVLMap cmp ord k0 val acc) rest

-- | Collect the key-value entries of a balanced map in ascending key order.
toAscListAVLMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. AVLMap cmp v -> [(k, v)]
toAscListAVLMap (MkAVLMap t) = toAscListAVL t

-- | Map a function over every stored value in a balanced map.
mapAVLMap ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {v} {w}.
    (v -> w) ->
    AVLMap cmp v ->
    AVLMap cmp w
mapAVLMap f (MkAVLMap t) = MkAVLMap (mapAVL f t)
