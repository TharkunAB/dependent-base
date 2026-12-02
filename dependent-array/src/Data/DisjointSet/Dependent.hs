{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}

{- | Domain-indexed linear mutable disjoint-set (union-find) structures
('DisjointSet') backed by unboxed 'MutableByteArray#' parent and rank arrays,
together with a Nieuwenhuis-Oliveras proof-producing edge-labeled union-find
forest ('ProofDisjointSet', 'UnionStep', 'UnionChain', 'findWithProofIx',
'findWithProofFin', 'foldUnionChain') for congruence closure and equality
solvers.
-}
module Data.DisjointSet.Dependent (
    -- * Fast path-halving disjoint-set
    DisjointSet,
    Ix,
    allocDisjointSet,
    mkDisjointIx,
    sizeDisjointSet,
    numComponents,
    findIx,
    findFin,
    sameSetIx,
    sameSetFin,
    unionIx,
    unionFin,
    freezeComponents,
    consumeDisjointSet,

    -- * Proof-producing edge-labeled union-find
    ProofDisjointSet,
    UnionDir (..),
    UnionStep (..),
    UnionChain (..),
    allocProofDisjointSet,
    sizeProofDisjointSet,
    numProofComponents,
    findProofRootIx,
    findProofRootFin,
    sameProofSetIx,
    sameProofSetFin,
    unionWithLabelIx,
    unionWithLabelFin,
    findWithProofIx,
    findWithProofFin,
    chainLength,
    chainLabels,
    foldUnionChain,
    consumeProofDisjointSet,
) where

import Data.Array.Dependent.Internal (Ix (..), finToIx)
import Data.Decision (Dec (..), DecEq (..))
import Data.DisjointSet.Dependent.Internal (
    DisjointSet,
    ProofDisjointSet,
    UnionDir (..),
    UnionStep (..),
    allocDisjointSet,
    allocProofDisjointSet,
    consumeDisjointSet,
    consumeProofDisjointSet,
    findFin,
    findIx,
    findProofRootFin,
    findProofRootIx,
    findWithProofIx,
    freezeComponents,
    mkDisjointIx,
    numComponents,
    numProofComponents,
    sameProofSetFin,
    sameProofSetIx,
    sameSetFin,
    sameSetIx,
    sizeDisjointSet,
    sizeProofDisjointSet,
    unionFin,
    unionIx,
    unionWithLabelFin,
    unionWithLabelIx,
 )
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import GHC.Exts (Int#, (-#), (==#), (>#))
import Prelude (Maybe (..))

-- | Statically endpoint-checked chain of oriented union steps from @u@ to @v@.
data UnionChain (n :: Nat) (e :: Type) (u :: Fin n) (v :: Fin n) where
    ChainRefl :: forall {n :: Nat} {e} {u :: Fin n}. UnionChain n e u u
    ChainFwd ::
        forall {n :: Nat} {e} {u :: Fin n} {v :: Fin n}.
        foreach (mid :: Fin n) ->
        e ->
        !(UnionChain n e mid v) ->
        UnionChain n e u v
    ChainBwd ::
        forall {n :: Nat} {e} {u :: Fin n} {v :: Fin n}.
        foreach (mid :: Fin n) ->
        e ->
        !(UnionChain n e mid v) ->
        UnionChain n e u v

-- | Count the number of union steps in a 'UnionChain'.
chainLength :: forall {n :: Nat} {e} {u :: Fin n} {v :: Fin n}. UnionChain n e u v -> Nat
chainLength ChainRefl = Zero
chainLength (ChainFwd _ _ rest) = Succ (chainLength rest)
chainLength (ChainBwd _ _ rest) = Succ (chainLength rest)

-- | Extract the sequence of oriented @(UnionDir, e)@ labels along a 'UnionChain'.
chainLabels :: forall {n :: Nat} {e} {u :: Fin n} {v :: Fin n}. UnionChain n e u v -> [(UnionDir, e)]
chainLabels ChainRefl = []
chainLabels (ChainFwd _ lbl rest) = (UnionFwd, lbl) : chainLabels rest
chainLabels (ChainBwd _ lbl rest) = (UnionBwd, lbl) : chainLabels rest

{- | Fold an endpoint-verified 'UnionChain' into any equivalence relation @r@
given reflexivity, transitivity, and forward/backward step interpreters.
-}
foldUnionChain ::
    forall {n :: Nat} {e} {r :: Fin n -> Fin n -> Type} {v :: Fin n}.
    (forall {x :: Fin n}. r x x) ->
    (forall {x :: Fin n} {y :: Fin n} {z :: Fin n}. r x y -> r y z -> r x z) ->
    (foreach (x :: Fin n) -> foreach (y :: Fin n) -> e -> r x y) ->
    (foreach (x :: Fin n) -> foreach (y :: Fin n) -> e -> r x y) ->
    foreach (u :: Fin n) ->
    UnionChain n e u v ->
    r u v
foldUnionChain reflR _ _ _ _ ChainRefl = reflR
foldUnionChain reflR transR fwdR bwdR u (ChainFwd mid lbl rest) =
    transR (fwdR u mid lbl) (foldUnionChain reflR transR fwdR bwdR mid rest)
foldUnionChain reflR transR fwdR bwdR u (ChainBwd mid lbl rest) =
    transR (bwdR u mid lbl) (foldUnionChain reflR transR fwdR bwdR mid rest)

ixToFin :: foreach (n :: Nat) -> Ix n -> Maybe (Fin n)
ixToFin n (UnsafeMkIx i#) = go n i#
  where
    go :: foreach (m :: Nat) -> Int# -> Maybe (Fin m)
    go Zero _ = Nothing
    go (Succ m') k# =
        case k# ==# 0# of
            1# -> Just FZ
            _ -> case k# ># 0# of
                1# -> case go m' (k# -# 1#) of
                    Nothing -> Nothing
                    Just f -> Just (FS f)
                _ -> Nothing

buildUnionChain ::
    forall {e}.
    foreach (n :: Nat) ->
    foreach (u :: Fin n) ->
    foreach (v :: Fin n) ->
    [UnionStep n e] ->
    Maybe (UnionChain n e u v)
buildUnionChain _ u v [] =
    case decEq u v of
        Yes Refl -> Just ChainRefl
        No _ -> Nothing
buildUnionChain n u v (MkUnionStep from to dir lbl : rest) =
    case (ixToFin n from, ixToFin n to) of
        (Just fFrom, Just fTo) ->
            case decEq u fFrom of
                No _ -> Nothing
                Yes Refl ->
                    case buildUnionChain n fTo v rest of
                        Nothing -> Nothing
                        Just tailChain ->
                            case dir of
                                UnionFwd -> Just (ChainFwd fTo lbl tailChain)
                                UnionBwd -> Just (ChainBwd fTo lbl tailChain)
        _ -> Nothing

{- | Explain why @u@ and @v@ are unified in a 'ProofDisjointSet' by returning a
statically endpoint-verified 'UnionChain' of oriented union steps from @u@ to
@v@, or 'Nothing' when @u@ and @v@ lie in distinct components.
-}
findWithProofFin ::
    forall {e}.
    foreach (n :: Nat) ->
    foreach (u :: Fin n) ->
    foreach (v :: Fin n) ->
    ProofDisjointSet n e %1 ->
    (Ur (Maybe (UnionChain n e u v)), ProofDisjointSet n e)
findWithProofFin n u v ds =
    case findWithProofIx (finToIx u) (finToIx v) ds of
        (Ur mbSteps, ds') ->
            case mbSteps of
                Nothing -> (Ur Nothing, ds')
                Just steps -> (Ur (buildUnionChain n u v steps), ds')
