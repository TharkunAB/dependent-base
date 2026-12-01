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

    -- * Sparse binary radix trie
    PosMap (..),
    NatMap (..),
    emptyNatMap (..),
    lookupPos (..),
    insertPos (..),
    deletePos (..),
    mapPosMap (..),
    sizePosMap (..),
    lookupBin (..),
    insertBin (..),
    deleteBin (..),
    mapNatMap (..),
    sizeNatMap (..),
    lookupNat,
    memberNat,
    insertNat,
    deleteNat,
    fromListNat,

    -- * Verified lookup specification laws
    lookupPosEmpty,
    lookupPosPNode,
    lookupPosInsertSame,
    lookupPosInsertOther,
    lookupPosDeleteSame,
    lookupPosDeleteOther,
    lookupPosMap,
    lookupBinEmpty,
    lookupBinInsertSame,
    lookupBinInsertOther,
    lookupBinDeleteSame,
    lookupBinDeleteOther,
    lookupBinMap,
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
    binToNat (..),
    deleteBin (..),
    deletePos (..),
    emptyNatMap (..),
    insertBin (..),
    insertPos (..),
    lookupBin (..),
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
 )
import Data.Type.Equality.Dependent (cong, cong2, trans, (:~:) (Refl))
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

-- | Look up a Peano 'Nat' key in a 'NatMap'.
lookupNat :: forall v. Nat -> NatMap v -> Maybe v
lookupNat n m = lookupBin (natToBin n) m

-- | Test whether a Peano 'Nat' key belongs to a 'NatMap'.
memberNat :: forall v. Nat -> NatMap v -> Bool
memberNat n m = case lookupNat n m of
    Nothing -> False
    Just _ -> True

-- | Insert or update a Peano 'Nat' key in a 'NatMap'.
insertNat :: forall v. Nat -> v -> NatMap v -> NatMap v
insertNat n val m = insertBin (natToBin n) val m

-- | Delete a Peano 'Nat' key from a 'NatMap'.
deleteNat :: forall v. Nat -> NatMap v -> NatMap v
deleteNat n m = deleteBin (natToBin n) m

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
