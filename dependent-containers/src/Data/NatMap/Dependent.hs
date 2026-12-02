{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Verified binary radix tries ('NatMap', 'PosMap') keyed by canonical binary
naturals ('BinNat', 'Pos') with O(log k) bit-addressed lookup, insertion, and
pruning deletion, together with full propositional specification laws.
-}
module Data.NatMap.Dependent (
    -- * Canonical binary keys and Peano conversion
    Pos (..),
    BinNat (..),
    succPos (..),
    succBin (..),
    posToNat (..),
    binToNat (..),
    natToBin (..),
    posSuccNat,
    binSuccNat,
    binNatRoundTrip,
    natToBinInj,

    -- * Sparse binary radix trie
    PosMap (..),
    NatMap (..),
    emptyNatMap (..),
    unionMaybe (..),
    lookupPos (..),
    insertPos (..),
    deletePos (..),
    adjustPos (..),
    unionWithPos (..),
    mapPosMap (..),
    sizePosMap (..),
    foldrWithKeyPos,
    lookupBin (..),
    insertBin (..),
    deleteBin (..),
    adjustBin (..),
    mapNatMap (..),
    sizeNatMap (..),
    foldrWithKeyBin,
    lookupNat (..),
    memberNat,
    insertNat (..),
    deleteNat (..),
    adjustNat (..),
    unionWithNat (..),
    foldrWithKeyNat,
    fromListNat,

    -- * Verified lookup specification laws
    lookupPosEmpty,
    lookupPosPNode,
    lookupPosInsertSame,
    lookupPosInsertOther,
    lookupPosDeleteSame,
    lookupPosDeleteOther,
    lookupPosAdjustSame,
    lookupPosAdjustOther,
    lookupPosUnionWith,
    lookupPosMap,
    lookupBinEmpty,
    lookupBinInsertSame,
    lookupBinInsertOther,
    lookupBinDeleteSame,
    lookupBinDeleteOther,
    lookupBinAdjustSame,
    lookupBinAdjustOther,
    lookupBinUnionWith,
    lookupBinMap,
    lookupNatEmpty,
    lookupNatInsertSame,
    lookupNatInsertOther,
    lookupNatDeleteSame,
    lookupNatDeleteOther,
    lookupNatAdjustSame,
    lookupNatAdjustOther,
    lookupNatUnionWith,
    lookupNatMap,
) where

import Data.Decision (Not, absurd)
import Data.Maybe.Dependent (fmapMaybe (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (congSucc, plusSucc)
import Data.NatMap.Dependent.Internal (
    BinNat (..),
    NatMap (..),
    Pos (..),
    PosMap (..),
    adjustBin (..),
    adjustNat (..),
    adjustPos (..),
    binToNat (..),
    deleteBin (..),
    deleteNat (..),
    deletePos (..),
    emptyNatMap (..),
    foldrWithKeyBin,
    foldrWithKeyNat,
    foldrWithKeyPos,
    insertBin (..),
    insertNat (..),
    insertPos (..),
    lookupBin (..),
    lookupNat (..),
    lookupPos (..),
    mapNatMap (..),
    mapPosMap (..),
    natToBin (..),
    pNode (..),
    posToNat (..),
    sizeNatMap (..),
    sizePosMap (..),
    succBin (..),
    succPos (..),
    unionMaybe (..),
    unionWithNat (..),
    unionWithPos (..),
 )
import Data.Type.Equality.Dependent (Inspect (..), cong, cong2, sym, trans, (:~:) (Refl))
import Prelude (Bool (..), Maybe (..))

-- | Incrementing a 'Pos' adds one to its 'Nat' value.
posSuccNat :: foreach (p :: Pos) -> posToNat (succPos p) :~: Succ (posToNat p)
posSuccNat POne = Refl
posSuccNat (PX0 _) = Refl
posSuccNat (PX1 p) =
    trans
        (cong2 plus (posSuccNat p) (posSuccNat p))
        (congSucc (plusSucc (posToNat p) (posToNat p)))

-- | Incrementing a 'BinNat' adds one to its 'Nat' value.
binSuccNat :: foreach (b :: BinNat) -> binToNat (succBin b) :~: Succ (binToNat b)
binSuccNat BZero = Refl
binSuccNat (BPos p) = posSuccNat p

-- | Converting 'Nat' to 'BinNat' and back is the identity.
binNatRoundTrip :: foreach (n :: Nat) -> binToNat (natToBin n) :~: n
binNatRoundTrip Zero = Refl
binNatRoundTrip (Succ n) =
    trans (binSuccNat (natToBin n)) (congSucc (binNatRoundTrip n))

-- | 'natToBin' is injective.
natToBinInj ::
    foreach (m :: Nat) ->
    foreach (n :: Nat) ->
    natToBin m :~: natToBin n ->
    m :~: n
natToBinInj m n eq =
    trans (sym (binNatRoundTrip m)) (trans (cong binToNat eq) (binNatRoundTrip n))

-- | Test whether a Peano 'Nat' key belongs to a 'NatMap'.
memberNat :: forall v. Nat -> NatMap v -> Bool
memberNat n m = case lookupNat n m of
    Nothing -> False
    Just _ -> True

-- | Build a 'NatMap' from a list of @(Nat, v)@ pairs; later duplicates overwrite earlier ones.
fromListNat :: forall v. [(Nat, v)] -> NatMap v
fromListNat = go emptyNatMap
  where
    go :: NatMap v -> [(Nat, v)] -> NatMap v
    go acc [] = acc
    go acc ((n, val) : rest) = go (insertNat n val acc) rest

-- | Looking up any positive key in 'PEmpty' returns 'Nothing'.
lookupPosEmpty :: forall v. foreach (p :: Pos) -> lookupPos p (PEmpty :: PosMap v) :~: Nothing
lookupPosEmpty _ = Refl

-- | Smart constructor 'pNode' agrees with 'PNode' on every lookup.
lookupPosPNode ::
    forall v.
    foreach (p :: Pos) ->
    foreach (mv :: Maybe v) ->
    foreach (l :: PosMap v) ->
    foreach (r :: PosMap v) ->
    lookupPos p (pNode mv l r) :~: lookupPos p (PNode mv l r)
lookupPosPNode p mv l r = case mv of
    Just _ -> Refl
    Nothing -> case l of
        PNode _ _ _ -> Refl
        PEmpty -> case r of
            PNode _ _ _ -> Refl
            PEmpty -> case p of
                POne -> Refl
                PX0 _ -> Refl
                PX1 _ -> Refl

-- | Looking up a positive key immediately after inserting it returns the inserted value.
lookupPosInsertSame ::
    forall v.
    foreach (p :: Pos) ->
    foreach (val :: v) ->
    foreach (m :: PosMap v) ->
    lookupPos p (insertPos p val m) :~: Just val
lookupPosInsertSame p val m = case m of
    PEmpty -> case p of
        POne -> Refl
        PX0 p' -> lookupPosInsertSame p' val PEmpty
        PX1 p' -> lookupPosInsertSame p' val PEmpty
    PNode _ l r -> case p of
        POne -> Refl
        PX0 p' -> lookupPosInsertSame p' val l
        PX1 p' -> lookupPosInsertSame p' val r

-- | Inserting a distinct positive key leaves lookups for @q@ unchanged.
lookupPosInsertOther ::
    forall v.
    foreach (q :: Pos) ->
    foreach (p :: Pos) ->
    Not (q :~: p) ->
    foreach (val :: v) ->
    foreach (m :: PosMap v) ->
    lookupPos q (insertPos p val m) :~: lookupPos q m
lookupPosInsertOther q p neq val m = case m of
    PEmpty -> case p of
        POne -> case q of
            POne -> absurd (neq Refl)
            PX0 _ -> Refl
            PX1 _ -> Refl
        PX0 p' -> case q of
            POne -> Refl
            PX0 q' -> lookupPosInsertOther q' p' (\eq -> neq (cong PX0 eq)) val PEmpty
            PX1 _ -> Refl
        PX1 p' -> case q of
            POne -> Refl
            PX0 _ -> Refl
            PX1 q' -> lookupPosInsertOther q' p' (\eq -> neq (cong PX1 eq)) val PEmpty
    PNode _ l r -> case p of
        POne -> case q of
            POne -> absurd (neq Refl)
            PX0 _ -> Refl
            PX1 _ -> Refl
        PX0 p' -> case q of
            POne -> Refl
            PX0 q' -> lookupPosInsertOther q' p' (\eq -> neq (cong PX0 eq)) val l
            PX1 _ -> Refl
        PX1 p' -> case q of
            POne -> Refl
            PX0 _ -> Refl
            PX1 q' -> lookupPosInsertOther q' p' (\eq -> neq (cong PX1 eq)) val r

-- | Looking up a positive key immediately after deleting it returns 'Nothing'.
lookupPosDeleteSame ::
    forall v.
    foreach (p :: Pos) ->
    foreach (m :: PosMap v) ->
    lookupPos p (deletePos p m) :~: Nothing
lookupPosDeleteSame p m = case m of
    PEmpty -> Refl
    PNode mv l r -> case p of
        POne -> lookupPosPNode POne Nothing l r
        PX0 p' ->
            trans
                (lookupPosPNode (PX0 p') mv (deletePos p' l) r)
                (lookupPosDeleteSame p' l)
        PX1 p' ->
            trans
                (lookupPosPNode (PX1 p') mv l (deletePos p' r))
                (lookupPosDeleteSame p' r)

-- | Deleting a distinct positive key leaves lookups for @q@ unchanged.
lookupPosDeleteOther ::
    forall v.
    foreach (q :: Pos) ->
    foreach (p :: Pos) ->
    Not (q :~: p) ->
    foreach (m :: PosMap v) ->
    lookupPos q (deletePos p m) :~: lookupPos q m
lookupPosDeleteOther q p neq m = case m of
    PEmpty -> Refl
    PNode mv l r -> case p of
        POne -> case q of
            POne -> absurd (neq Refl)
            PX0 q' -> lookupPosPNode (PX0 q') Nothing l r
            PX1 q' -> lookupPosPNode (PX1 q') Nothing l r
        PX0 p' -> case q of
            POne -> lookupPosPNode POne mv (deletePos p' l) r
            PX0 q' ->
                trans
                    (lookupPosPNode (PX0 q') mv (deletePos p' l) r)
                    (lookupPosDeleteOther q' p' (\eq -> neq (cong PX0 eq)) l)
            PX1 q' -> lookupPosPNode (PX1 q') mv (deletePos p' l) r
        PX1 p' -> case q of
            POne -> lookupPosPNode POne mv l (deletePos p' r)
            PX0 q' -> lookupPosPNode (PX0 q') mv l (deletePos p' r)
            PX1 q' ->
                trans
                    (lookupPosPNode (PX1 q') mv l (deletePos p' r))
                    (lookupPosDeleteOther q' p' (\eq -> neq (cong PX1 eq)) r)

-- | 'mapPosMap' commutes with 'lookupPos'.
lookupPosMap ::
    forall v w.
    foreach (f :: v -> w) ->
    foreach (p :: Pos) ->
    foreach (m :: PosMap v) ->
    lookupPos p (mapPosMap f m) :~: fmapMaybe f (lookupPos p m)
lookupPosMap f p m = case m of
    PEmpty -> Refl
    PNode _ l r -> case p of
        POne -> Refl
        PX0 p' -> lookupPosMap f p' l
        PX1 p' -> lookupPosMap f p' r

-- | Looking up any key in an empty 'NatMap' returns 'Nothing'.
lookupBinEmpty ::
    forall v.
    foreach (k :: BinNat) ->
    lookupBin k (MkNatMap Nothing PEmpty :: NatMap v) :~: Nothing
lookupBinEmpty BZero = Refl
lookupBinEmpty (BPos _) = Refl

-- | Looking up a key immediately after inserting it in a 'NatMap' returns the inserted value.
lookupBinInsertSame ::
    forall v.
    foreach (k :: BinNat) ->
    foreach (val :: v) ->
    foreach (m :: NatMap v) ->
    lookupBin k (insertBin k val m) :~: Just val
lookupBinInsertSame k val m = case m of
    MkNatMap _ pm -> case k of
        BZero -> Refl
        BPos p -> lookupPosInsertSame p val pm

-- | Inserting a distinct key leaves lookups for @q@ unchanged in a 'NatMap'.
lookupBinInsertOther ::
    forall v.
    foreach (q :: BinNat) ->
    foreach (k :: BinNat) ->
    Not (q :~: k) ->
    foreach (val :: v) ->
    foreach (m :: NatMap v) ->
    lookupBin q (insertBin k val m) :~: lookupBin q m
lookupBinInsertOther q k neq val m = case m of
    MkNatMap _ pm -> case k of
        BZero -> case q of
            BZero -> absurd (neq Refl)
            BPos _ -> Refl
        BPos p -> case q of
            BZero -> Refl
            BPos q' -> lookupPosInsertOther q' p (\eq -> neq (cong BPos eq)) val pm

-- | Looking up a key immediately after deleting it in a 'NatMap' returns 'Nothing'.
lookupBinDeleteSame ::
    forall v.
    foreach (k :: BinNat) ->
    foreach (m :: NatMap v) ->
    lookupBin k (deleteBin k m) :~: Nothing
lookupBinDeleteSame k m = case m of
    MkNatMap _ pm -> case k of
        BZero -> Refl
        BPos p -> lookupPosDeleteSame p pm

-- | Deleting a distinct key leaves lookups for @q@ unchanged in a 'NatMap'.
lookupBinDeleteOther ::
    forall v.
    foreach (q :: BinNat) ->
    foreach (k :: BinNat) ->
    Not (q :~: k) ->
    foreach (m :: NatMap v) ->
    lookupBin q (deleteBin k m) :~: lookupBin q m
lookupBinDeleteOther q k neq m = case m of
    MkNatMap _ pm -> case k of
        BZero -> case q of
            BZero -> absurd (neq Refl)
            BPos _ -> Refl
        BPos p -> case q of
            BZero -> Refl
            BPos q' -> lookupPosDeleteOther q' p (\eq -> neq (cong BPos eq)) pm

-- | 'mapNatMap' commutes with 'lookupBin'.
lookupBinMap ::
    forall v w.
    foreach (f :: v -> w) ->
    foreach (k :: BinNat) ->
    foreach (m :: NatMap v) ->
    lookupBin k (mapNatMap f m) :~: fmapMaybe f (lookupBin k m)
lookupBinMap f k m = case m of
    MkNatMap _ pm -> case k of
        BZero -> Refl
        BPos p -> lookupPosMap f p pm

-- | Adjusting a positive key applies @f@ to the stored value (if any) at that key.
lookupPosAdjustSame ::
    forall v.
    foreach (f :: v -> v) ->
    foreach (p :: Pos) ->
    foreach (m :: PosMap v) ->
    lookupPos p (adjustPos f p m) :~: fmapMaybe f (lookupPos p m)
lookupPosAdjustSame f p m = case m of
    PEmpty -> Refl
    PNode _ l r -> case p of
        POne -> Refl
        PX0 p' -> lookupPosAdjustSame f p' l
        PX1 p' -> lookupPosAdjustSame f p' r

-- | Adjusting a positive key leaves lookups at distinct positive keys unchanged.
lookupPosAdjustOther ::
    forall v.
    foreach (f :: v -> v) ->
    foreach (q :: Pos) ->
    foreach (p :: Pos) ->
    Not (q :~: p) ->
    foreach (m :: PosMap v) ->
    lookupPos q (adjustPos f p m) :~: lookupPos q m
lookupPosAdjustOther f q p neq m = case m of
    PEmpty -> Refl
    PNode _ l r -> case p of
        POne -> case q of
            POne -> absurd (neq Refl)
            PX0 _ -> Refl
            PX1 _ -> Refl
        PX0 p' -> case q of
            POne -> Refl
            PX0 q' -> lookupPosAdjustOther f q' p' (\eq -> neq (cong PX0 eq)) l
            PX1 _ -> Refl
        PX1 p' -> case q of
            POne -> Refl
            PX0 _ -> Refl
            PX1 q' -> lookupPosAdjustOther f q' p' (\eq -> neq (cong PX1 eq)) r

unionMaybeNothingR ::
    forall v.
    foreach (f :: v -> v -> v) ->
    foreach (mx :: Maybe v) ->
    unionMaybe f mx Nothing :~: mx
unionMaybeNothingR _ Nothing = Refl
unionMaybeNothingR _ (Just _) = Refl

-- | Looking up a positive key in a union combines both lookups with 'unionMaybe'.
lookupPosUnionWith ::
    forall v.
    foreach (f :: v -> v -> v) ->
    foreach (p :: Pos) ->
    foreach (m1 :: PosMap v) ->
    foreach (m2 :: PosMap v) ->
    lookupPos p (unionWithPos f m1 m2) :~: unionMaybe f (lookupPos p m1) (lookupPos p m2)
lookupPosUnionWith f p m1 m2 = case m1 of
    PEmpty -> Refl
    PNode mv1 l1 r1 -> case m2 of
        PEmpty -> case p of
            POne -> sym (unionMaybeNothingR f mv1)
            PX0 p' -> sym (unionMaybeNothingR f (lookupPos p' l1))
            PX1 p' -> sym (unionMaybeNothingR f (lookupPos p' r1))
        PNode _ l2 r2 -> case p of
            POne -> Refl
            PX0 p' -> lookupPosUnionWith f p' l1 l2
            PX1 p' -> lookupPosUnionWith f p' r1 r2

-- | Adjusting a 'BinNat' key applies @f@ to the stored value (if any) at that key.
lookupBinAdjustSame ::
    forall v.
    foreach (f :: v -> v) ->
    foreach (k :: BinNat) ->
    foreach (m :: NatMap v) ->
    lookupBin k (adjustBin f k m) :~: fmapMaybe f (lookupBin k m)
lookupBinAdjustSame f k m = case m of
    MkNatMap _ pm -> case k of
        BZero -> Refl
        BPos p -> lookupPosAdjustSame f p pm

-- | Adjusting a 'BinNat' key leaves lookups at distinct keys unchanged.
lookupBinAdjustOther ::
    forall v.
    foreach (f :: v -> v) ->
    foreach (q :: BinNat) ->
    foreach (k :: BinNat) ->
    Not (q :~: k) ->
    foreach (m :: NatMap v) ->
    lookupBin q (adjustBin f k m) :~: lookupBin q m
lookupBinAdjustOther f q k neq m = case m of
    MkNatMap _ pm -> case k of
        BZero -> case q of
            BZero -> absurd (neq Refl)
            BPos _ -> Refl
        BPos p -> case q of
            BZero -> Refl
            BPos q' -> lookupPosAdjustOther f q' p (\eq -> neq (cong BPos eq)) pm

-- | Looking up a 'BinNat' key in a union combines both lookups with 'unionMaybe'.
lookupBinUnionWith ::
    forall v.
    foreach (f :: v -> v -> v) ->
    foreach (k :: BinNat) ->
    foreach (m1 :: NatMap v) ->
    foreach (m2 :: NatMap v) ->
    lookupBin k (unionWithNat f m1 m2) :~: unionMaybe f (lookupBin k m1) (lookupBin k m2)
lookupBinUnionWith f k m1 m2 = case m1 of
    MkNatMap _ pm1 -> case m2 of
        MkNatMap _ pm2 -> case k of
            BZero -> Refl
            BPos p -> lookupPosUnionWith f p pm1 pm2

-- | Looking up any 'Nat' key in an empty 'NatMap' returns 'Nothing'.
lookupNatEmpty ::
    forall v.
    foreach (n :: Nat) ->
    lookupNat n (MkNatMap Nothing PEmpty :: NatMap v) :~: Nothing
lookupNatEmpty n = case Reveal (natToBin n) Refl of
    Reveal b Refl -> lookupBinEmpty @v b

-- | Looking up a 'Nat' key immediately after inserting it returns the inserted value.
lookupNatInsertSame ::
    forall v.
    foreach (n :: Nat) ->
    foreach (val :: v) ->
    foreach (m :: NatMap v) ->
    lookupNat n (insertNat n val m) :~: Just val
lookupNatInsertSame n val m = case Reveal (natToBin n) Refl of
    Reveal b Refl -> lookupBinInsertSame b val m

-- | Inserting a distinct 'Nat' key leaves lookups for @q@ unchanged.
lookupNatInsertOther ::
    forall v.
    foreach (q :: Nat) ->
    foreach (n :: Nat) ->
    Not (q :~: n) ->
    foreach (val :: v) ->
    foreach (m :: NatMap v) ->
    lookupNat q (insertNat n val m) :~: lookupNat q m
lookupNatInsertOther q n neq val m = case Reveal (natToBin q) Refl of
    Reveal bq Refl -> case Reveal (natToBin n) Refl of
        Reveal bn Refl ->
            lookupBinInsertOther bq bn (\beq -> neq (natToBinInj q n beq)) val m

-- | Looking up a 'Nat' key immediately after deleting it returns 'Nothing'.
lookupNatDeleteSame ::
    forall v.
    foreach (n :: Nat) ->
    foreach (m :: NatMap v) ->
    lookupNat n (deleteNat n m) :~: Nothing
lookupNatDeleteSame n m = case Reveal (natToBin n) Refl of
    Reveal b Refl -> lookupBinDeleteSame b m

-- | Deleting a distinct 'Nat' key leaves lookups for @q@ unchanged.
lookupNatDeleteOther ::
    forall v.
    foreach (q :: Nat) ->
    foreach (n :: Nat) ->
    Not (q :~: n) ->
    foreach (m :: NatMap v) ->
    lookupNat q (deleteNat n m) :~: lookupNat q m
lookupNatDeleteOther q n neq m = case Reveal (natToBin q) Refl of
    Reveal bq Refl -> case Reveal (natToBin n) Refl of
        Reveal bn Refl ->
            lookupBinDeleteOther bq bn (\beq -> neq (natToBinInj q n beq)) m

-- | Adjusting a 'Nat' key applies @f@ to the stored value (if any) at that key.
lookupNatAdjustSame ::
    forall v.
    foreach (f :: v -> v) ->
    foreach (n :: Nat) ->
    foreach (m :: NatMap v) ->
    lookupNat n (adjustNat f n m) :~: fmapMaybe f (lookupNat n m)
lookupNatAdjustSame f n m = case Reveal (natToBin n) Refl of
    Reveal b Refl -> lookupBinAdjustSame f b m

-- | Adjusting a 'Nat' key leaves lookups at distinct 'Nat' keys unchanged.
lookupNatAdjustOther ::
    forall v.
    foreach (f :: v -> v) ->
    foreach (q :: Nat) ->
    foreach (n :: Nat) ->
    Not (q :~: n) ->
    foreach (m :: NatMap v) ->
    lookupNat q (adjustNat f n m) :~: lookupNat q m
lookupNatAdjustOther f q n neq m = case Reveal (natToBin q) Refl of
    Reveal bq Refl -> case Reveal (natToBin n) Refl of
        Reveal bn Refl ->
            lookupBinAdjustOther f bq bn (\beq -> neq (natToBinInj q n beq)) m

-- | Looking up a 'Nat' key in a union combines both lookups with 'unionMaybe'.
lookupNatUnionWith ::
    forall v.
    foreach (f :: v -> v -> v) ->
    foreach (n :: Nat) ->
    foreach (m1 :: NatMap v) ->
    foreach (m2 :: NatMap v) ->
    lookupNat n (unionWithNat f m1 m2) :~: unionMaybe f (lookupNat n m1) (lookupNat n m2)
lookupNatUnionWith f n m1 m2 = case Reveal (natToBin n) Refl of
    Reveal b Refl -> lookupBinUnionWith f b m1 m2

-- | 'mapNatMap' commutes with 'lookupNat'.
lookupNatMap ::
    forall v w.
    foreach (f :: v -> w) ->
    foreach (n :: Nat) ->
    foreach (m :: NatMap v) ->
    lookupNat n (mapNatMap f m) :~: fmapMaybe f (lookupNat n m)
lookupNatMap f n m = case Reveal (natToBin n) Refl of
    Reveal b Refl -> lookupBinMap f b m
