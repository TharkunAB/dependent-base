{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Intrinsically bound-indexed, color-invariant, and black-height-balanced
Red-Black trees ('RB') and root-blackened maps ('RBMap'). Every 'RB' node
enforces global binary search tree ordering @(lo, hi)@, the no-red-red color
invariant, and uniform black-height @bh@ in its type, using zero-bit equality
proofs and a single-object 4-word node layout.
-}
module Data.Tree.RedBlack.Dependent (
    -- * Colors and intrinsically verified Red-Black trees
    Color (..),
    RB (..),
    AnyRB (..),
    AlmostRB (..),
    emptyRB,
    singletonRB,
    nullRB,
    sizeRB,
    blackHeightRB,
    lookupRB,
    insertB,
    insertAny,
    mapRB,
    toAscListRB,

    -- * Black-height-erased Red-Black map wrapper
    RBMap (..),
    emptyRBMap,
    singletonRBMap,
    nullRBMap,
    sizeRBMap,
    blackHeightRBMap,
    lookupRBMap,
    memberRBMap,
    insertRBMap,
    fromListRBMap,
    toAscListRBMap,
    mapRBMap,
) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Ord.Dependent (Ordering (..))
import Data.Relation.Dependent (IsTotalOrder (..), OrdW (..))
import Data.Tree.AVL.Dependent (cmpExtTrans)
import Data.Tree.BST.Dependent (Ext (..), cmpExt (..))
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Bool (..), Maybe (..))

{- Note [Zero-bit 4-word Red-Black tree representation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Both internal constructors 'RNode' and 'BNode' place @foreach (k0 :: k) ->@
before the existential child colors (on 'BNode') and zero-bit bound equality
constraints @(cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>@.
Each node therefore occupies a single heap object of 4 payload words
@(k0, v, l, r)@, matching an unverified Haskell Red-Black tree exactly while
statically enforcing global ordering, no red-red parent-child pairs, and
uniform black-height across all root-to-leaf paths.

Insertion uses Okasaki rebalancing split into 'insertB' (inserting into a black
subtree, yielding a valid 'AnyRB' of unchanged black-height) and 'insertAny'
(inserting into a subtree of arbitrary color, yielding 'AlmostRB' that permits
one temporary red-red violation immediately repaired by the enclosing 'BNode'
via 'balanceL' or 'balanceR').
-}

-- | Node color in a Red-Black tree.
data Color = R | B

{- | Bound-indexed Red-Black tree with root color @c@ and black-height @bh@.
Leaves are black with black-height 'Zero'; red nodes require black children of
equal black-height; black nodes allow children of any color and increment @bh@.
-}
data RB (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) (hi :: Ext k) (c :: Color) (bh :: Nat) (v :: Type) where
    RBLeaf :: RB cmp lo hi B Zero v
    RNode ::
        foreach (k0 :: k) ->
        (c ~ R, cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
        v ->
        !(RB cmp lo (Key k0) B bh v) ->
        !(RB cmp (Key k0) hi B bh v) ->
        RB cmp lo hi c bh v
    BNode ::
        foreach (k0 :: k) ->
        forall (cl :: Color) (cr :: Color) (bh' :: Nat).
        (c ~ B, bh ~ Succ bh', cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
        v ->
        !(RB cmp lo (Key k0) cl bh' v) ->
        !(RB cmp (Key k0) hi cr bh' v) ->
        RB cmp lo hi c bh v

-- | Valid Red-Black tree of black-height @bh@ with an existential root color.
data AnyRB (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) (hi :: Ext k) (bh :: Nat) (v :: Type) where
    MkAnyRB ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {c :: Color} {bh :: Nat} {v}.
        !(RB cmp lo hi c bh v) ->
        AnyRB cmp lo hi bh v

{- | Intermediate insertion result: either a valid Red-Black tree ('AlmostOK')
or a temporary red root whose children have arbitrary colors ('AlmostRR'),
which the enclosing 'BNode' rebalances immediately.
-}
data AlmostRB (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) (hi :: Ext k) (bh :: Nat) (v :: Type) where
    AlmostOK ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {c :: Color} {bh :: Nat} {v}.
        !(RB cmp lo hi c bh v) ->
        AlmostRB cmp lo hi bh v
    AlmostRR ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {bh :: Nat} {v}.
        foreach (k0 :: k) ->
        forall (cl :: Color) (cr :: Color).
        (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
        v ->
        !(RB cmp lo (Key k0) cl bh v) ->
        !(RB cmp (Key k0) hi cr bh v) ->
        AlmostRB cmp lo hi bh v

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

-- | The empty Red-Black tree (black, black-height 'Zero').
emptyRB :: forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}. RB cmp lo hi B Zero v
emptyRB = RBLeaf

-- | Construct a singleton black Red-Black tree of black-height @Succ Zero@.
singletonRB ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {v}.
    foreach (k0 :: k) ->
    (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
    v ->
    RB cmp lo hi B (Succ Zero) v
singletonRB k0 val = BNode k0 val RBLeaf RBLeaf

-- | Test whether a Red-Black tree is empty.
nullRB ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {c :: Color} {bh :: Nat} {v}.
    RB cmp lo hi c bh v ->
    Bool
nullRB RBLeaf = True
nullRB (RNode _ _ _ _) = False
nullRB (BNode _ _ _ _) = False

-- | Count the entries stored in a Red-Black tree.
sizeRB ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {c :: Color} {bh :: Nat} {v}.
    RB cmp lo hi c bh v ->
    Nat
sizeRB RBLeaf = Zero
sizeRB (RNode _ _ l r) = Succ (plus (sizeRB l) (sizeRB r))
sizeRB (BNode _ _ l r) = Succ (plus (sizeRB l) (sizeRB r))

-- | Compute the black-height of a Red-Black tree along its left spine.
blackHeightRB ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {c :: Color} {bh :: Nat} {v}.
    RB cmp lo hi c bh v ->
    Nat
blackHeightRB RBLeaf = Zero
blackHeightRB (RNode _ _ l _) = blackHeightRB l
blackHeightRB (BNode _ _ l _) = Succ (blackHeightRB l)

-- | Look up key @q@ in a Red-Black tree.
lookupRB ::
    forall {k} {lo :: Ext k} {hi :: Ext k} {c :: Color} {bh :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    RB cmp lo hi c bh v ->
    Maybe v
lookupRB cmp q t = case t of
    RBLeaf -> Nothing
    RNode k0 v l r -> case cmp q k0 of
        LT -> lookupRB cmp q l
        EQ -> Just v
        GT -> lookupRB cmp q r
    BNode k0 v l r -> case cmp q k0 of
        LT -> lookupRB cmp q l
        EQ -> Just v
        GT -> lookupRB cmp q r

-- | Rebalance a black node whose left child may contain a temporary red-red violation.
balanceL ::
    forall {k} {cr :: Color} {bh :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    foreach (hi :: Ext k) ->
    foreach (k0 :: k) ->
    (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
    v ->
    AlmostRB cmp lo (Key k0) bh v ->
    RB cmp (Key k0) hi cr bh v ->
    AnyRB cmp lo hi (Succ bh) v
balanceL cmp ord lo hi k0 v0 lRes r = case lRes of
    AlmostOK l' -> MkAnyRB (BNode k0 v0 l' r)
    AlmostRR kl vl ll lr -> case ll of
        RNode kll vll lll llr ->
            case cmpExtTrans cmp ord (Key kl) (Key k0) hi Refl Refl of
                Refl ->
                    MkAnyRB (RNode kl vl (BNode kll vll lll llr) (BNode k0 v0 lr r))
        RBLeaf -> case lr of
            RNode klr vlr lrl lrr ->
                case cmpExtTrans cmp ord lo (Key kl) (Key klr) Refl Refl of
                    Refl -> case cmpExtTrans cmp ord (Key klr) (Key k0) hi Refl Refl of
                        Refl ->
                            MkAnyRB (RNode klr vlr (BNode kl vl RBLeaf lrl) (BNode k0 v0 lrr r))
            RBLeaf -> MkAnyRB (BNode k0 v0 (RNode kl vl RBLeaf RBLeaf) r)
        BNode _ _ _ _ -> case lr of
            RNode klr vlr lrl lrr ->
                case cmpExtTrans cmp ord lo (Key kl) (Key klr) Refl Refl of
                    Refl -> case cmpExtTrans cmp ord (Key klr) (Key k0) hi Refl Refl of
                        Refl ->
                            MkAnyRB (RNode klr vlr (BNode kl vl ll lrl) (BNode k0 v0 lrr r))
            BNode _ _ _ _ -> MkAnyRB (BNode k0 v0 (RNode kl vl ll lr) r)

-- | Rebalance a black node whose right child may contain a temporary red-red violation.
balanceR ::
    forall {k} {cl :: Color} {bh :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    foreach (hi :: Ext k) ->
    foreach (k0 :: k) ->
    (cmpExt cmp lo (Key k0) ~ LT, cmpExt cmp (Key k0) hi ~ LT) =>
    v ->
    RB cmp lo (Key k0) cl bh v ->
    AlmostRB cmp (Key k0) hi bh v ->
    AnyRB cmp lo hi (Succ bh) v
balanceR cmp ord lo hi k0 v0 l rRes = case rRes of
    AlmostOK r' -> MkAnyRB (BNode k0 v0 l r')
    AlmostRR kr vr rl rr -> case rr of
        RNode krr vrr rrl rrr ->
            case cmpExtTrans cmp ord lo (Key k0) (Key kr) Refl Refl of
                Refl ->
                    MkAnyRB (RNode kr vr (BNode k0 v0 l rl) (BNode krr vrr rrl rrr))
        RBLeaf -> case rl of
            RNode krl vrl rll rlr ->
                case cmpExtTrans cmp ord lo (Key k0) (Key krl) Refl Refl of
                    Refl -> case cmpExtTrans cmp ord (Key krl) (Key kr) hi Refl Refl of
                        Refl ->
                            MkAnyRB (RNode krl vrl (BNode k0 v0 l rll) (BNode kr vr rlr RBLeaf))
            RBLeaf -> MkAnyRB (BNode k0 v0 l (RNode kr vr RBLeaf RBLeaf))
        BNode _ _ _ _ -> case rl of
            RNode krl vrl rll rlr ->
                case cmpExtTrans cmp ord lo (Key k0) (Key krl) Refl Refl of
                    Refl -> case cmpExtTrans cmp ord (Key krl) (Key kr) hi Refl Refl of
                        Refl ->
                            MkAnyRB (RNode krl vrl (BNode k0 v0 l rll) (BNode kr vr rlr rr))
            BNode _ _ _ _ -> MkAnyRB (BNode k0 v0 l (RNode kr vr rl rr))

-- | Insert or update @(q, val)@ in a black Red-Black tree, preserving black-height.
insertB ::
    forall {k} {bh :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    foreach (hi :: Ext k) ->
    foreach (q :: k) ->
    (cmpExt cmp lo (Key q) ~ LT, cmpExt cmp (Key q) hi ~ LT) =>
    v ->
    RB cmp lo hi B bh v ->
    AnyRB cmp lo hi bh v
insertB cmp ord lo hi q val t = case t of
    RBLeaf -> MkAnyRB (RNode q val RBLeaf RBLeaf)
    BNode k0 v0 l r -> case cmpOrdW cmp q k0 of
        EQW -> MkAnyRB (BNode k0 val l r)
        LTW -> balanceL cmp ord lo hi k0 v0 (insertAny cmp ord lo (Key k0) q val l) r
        GTW -> case ord of
            MkIsTotalOrder _ _ fl _ ->
                case fl q k0 (Refl :: cmp q k0 :~: GT) of
                    Refl -> balanceR cmp ord lo hi k0 v0 l (insertAny cmp ord (Key k0) hi q val r)

-- | Insert or update @(q, val)@ in a Red-Black subtree of arbitrary root color.
insertAny ::
    forall {k} {c :: Color} {bh :: Nat} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    foreach (hi :: Ext k) ->
    foreach (q :: k) ->
    (cmpExt cmp lo (Key q) ~ LT, cmpExt cmp (Key q) hi ~ LT) =>
    v ->
    RB cmp lo hi c bh v ->
    AlmostRB cmp lo hi bh v
insertAny cmp ord lo hi q val t = case t of
    RBLeaf -> AlmostOK (RNode q val RBLeaf RBLeaf)
    BNode _ _ _ _ -> case insertB cmp ord lo hi q val t of
        MkAnyRB t' -> AlmostOK t'
    RNode k0 v0 l r -> case cmpOrdW cmp q k0 of
        EQW -> AlmostOK (RNode k0 val l r)
        LTW -> case insertB cmp ord lo (Key k0) q val l of
            MkAnyRB l' -> AlmostRR k0 v0 l' r
        GTW -> case ord of
            MkIsTotalOrder _ _ fl _ ->
                case fl q k0 (Refl :: cmp q k0 :~: GT) of
                    Refl -> case insertB cmp ord (Key k0) hi q val r of
                        MkAnyRB r' -> AlmostRR k0 v0 l r'

-- | Map a function over every value in a Red-Black tree, preserving keys, colors, and black-height.
mapRB ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {c :: Color} {bh :: Nat} {v} {w}.
    (v -> w) ->
    RB cmp lo hi c bh v ->
    RB cmp lo hi c bh w
mapRB _ RBLeaf = RBLeaf
mapRB f (RNode k0 v l r) = RNode k0 (f v) (mapRB f l) (mapRB f r)
mapRB f (BNode k0 v l r) = BNode k0 (f v) (mapRB f l) (mapRB f r)

-- | Collect the key-value entries of a Red-Black tree in ascending key order in linear time.
toAscListRB ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {hi :: Ext k} {c :: Color} {bh :: Nat} {v}.
    RB cmp lo hi c bh v ->
    [(k, v)]
toAscListRB t = go t []
  where
    go ::
        forall {lo0 :: Ext k} {hi0 :: Ext k} {c0 :: Color} {bh0 :: Nat}.
        RB cmp lo0 hi0 c0 bh0 v ->
        [(k, v)] ->
        [(k, v)]
    go RBLeaf rest = rest
    go (RNode k0 v l r) rest = go l ((k0, v) : go r rest)
    go (BNode k0 v l r) rest = go l ((k0, v) : go r rest)

-- | Root-blackened, black-height-erased map backed by an intrinsically verified 'RB' tree.
data RBMap (cmp :: k %U -> k %U -> Ordering) (v :: Type) where
    MkRBMap ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {bh :: Nat} {v}.
        RB cmp NegInf PosInf B bh v ->
        RBMap cmp v

-- | Blacken the root of any valid Red-Black tree to produce an 'RBMap'.
blackenRoot ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {bh :: Nat} {v}.
    AnyRB cmp NegInf PosInf bh v ->
    RBMap cmp v
blackenRoot (MkAnyRB t) = case t of
    RBLeaf -> MkRBMap RBLeaf
    BNode _ _ _ _ -> MkRBMap t
    RNode k0 v0 l r -> MkRBMap (BNode k0 v0 l r)

-- | The empty Red-Black map.
emptyRBMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. RBMap cmp v
emptyRBMap = MkRBMap emptyRB

-- | Construct a singleton Red-Black map.
singletonRBMap ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {v}.
    foreach (k0 :: k) ->
    v ->
    RBMap cmp v
singletonRBMap k0 val = MkRBMap (singletonRB k0 val)

-- | Test whether a Red-Black map is empty.
nullRBMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. RBMap cmp v -> Bool
nullRBMap (MkRBMap t) = nullRB t

-- | Count the entries stored in a Red-Black map.
sizeRBMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. RBMap cmp v -> Nat
sizeRBMap (MkRBMap t) = sizeRB t

-- | Return the black-height of a Red-Black map.
blackHeightRBMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. RBMap cmp v -> Nat
blackHeightRBMap (MkRBMap t) = blackHeightRB t

-- | Look up key @q@ in a Red-Black map.
lookupRBMap ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    RBMap cmp v ->
    Maybe v
lookupRBMap cmp q (MkRBMap t) = lookupRB cmp q t

-- | Test whether key @q@ belongs to a Red-Black map.
memberRBMap ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    RBMap cmp v ->
    Bool
memberRBMap cmp q m = case lookupRBMap cmp q m of
    Nothing -> False
    Just _ -> True

-- | Insert or update @(q, val)@ in a Red-Black map.
insertRBMap ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (q :: k) ->
    v ->
    RBMap cmp v ->
    RBMap cmp v
insertRBMap cmp ord q val (MkRBMap t) =
    blackenRoot (insertB cmp ord NegInf PosInf q val t)

-- | Build a Red-Black map from a list of key-value pairs; later duplicates overwrite earlier ones.
fromListRBMap ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    [(k, v)] ->
    RBMap cmp v
fromListRBMap cmp ord = go emptyRBMap
  where
    go :: RBMap cmp v -> [(k, v)] -> RBMap cmp v
    go acc [] = acc
    go acc ((k0, val) : rest) = go (insertRBMap cmp ord k0 val acc) rest

-- | Collect the key-value entries of a Red-Black map in ascending key order.
toAscListRBMap :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. RBMap cmp v -> [(k, v)]
toAscListRBMap (MkRBMap t) = toAscListRB t

-- | Map a function over every stored value in a Red-Black map.
mapRBMap ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {v} {w}.
    (v -> w) ->
    RBMap cmp v ->
    RBMap cmp w
mapRBMap f (MkRBMap t) = MkRBMap (mapRB f t)
