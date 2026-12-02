{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Vertex-count-indexed finite directed graphs ('Graph'), verified directed
path witnesses ('Path'), constructive shortest-path BFS ('findPathGraph'),
reachability ('reachableGraph'), Kahn topological sorting ('topSortGraph')
with constructive DAG witnesses ('TopOrder', 'topSortGraphCertified',
'topOrderNoCycle'), Kosaraju strongly connected components ('sccGraph') with
verified condensation DAGs ('SccCondensation', 'sccCondensationGraph'),
edge-labeled graphs with proof-producing BFS ('LabeledGraph', 'LabeledPath',
'findLabeledPath', 'foldLabeledPath'), and weighted graphs with constructive
Dijkstra shortest paths ('WeightedGraph', 'WeightedPath', 'dijkstraGraph').
-}
module Data.Graph.Dependent (
    -- * Indexed finite directed graphs
    Graph,
    Edge,
    emptyGraph,
    verticesGraph,
    neighborsGraph,
    addEdgeGraph,
    fromEdgesGraph,
    edgesGraph,
    outDegreeGraph,
    inDegreesGraph,
    reverseGraph,

    -- * Verified directed path witnesses
    Path (..),
    pathEdge,
    pathAppend,
    pathSnoc,
    pathLength,
    pathVertices,

    -- * Graph traversal, topological sort, and SCCs
    findPathGraph,
    reachableGraph,
    topSortGraph,
    hasCycleGraph,
    isValidTopOrder,
    sccGraph,

    -- * Verified DAG topological-order and SCC condensation witnesses
    EdgeRankOrdered (..),
    SubRankOrdered (..),
    TopOrder,
    topOrderList,
    topOrderEdgeLt,
    topOrderPathLe,
    topOrderNoCycle,
    topSortGraphCertified,
    SccCondensation (..),
    sccCondensationGraph,

    -- * Edge-labeled directed graphs and proof-producing BFS
    LabeledGraph,
    LabeledEdge,
    LabeledPath (..),
    emptyLabeledGraph,
    addLabeledEdge,
    addSymLabeledEdge,
    fromLabeledEdges,
    lPathEdge,
    lPathAppend,
    lPathSnoc,
    lPathLength,
    lPathVertices,
    lPathLabels,
    foldLabeledPath,
    findLabeledPath,

    -- * Weighted graphs and constructive Dijkstra shortest paths
    WeightedGraph,
    WeightedEdge,
    WeightedPath (..),
    emptyWeightedGraph,
    addWeightedEdge,
    fromWeightedEdges,
    wPathSnoc,
    wPathCost,
    wPathVertices,
    dijkstraGraph,
) where

import Data.Bool.Dependent (Bool (..))
import Data.Decision (Dec (..), DecEq (..), Not)
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.List.Dependent (size)
import Data.List.Dependent.All (Any (..), Elem)
import Data.List.Env.Dependent (
    Sub (..),
    idThinReveal,
    lookupIdFinSub,
    lookupSub (..),
    renToSub (..),
 )
import Data.List.Thinning.Dependent (IdThin)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), plus)
import Data.Nat.Dependent.Properties (decLE)
import Data.Nat.Order.Dependent (leRefl, leTrans, ltIrrefl, ltLeTrans, ltToLe)
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Vec.Dependent (
    Vec (..),
    fromListVec,
    lookupVec (..),
    replicateVec,
    tabulateVec,
    toListVec,
    updateAtVec,
 )
import Prelude (Maybe (..), const, foldr, id, reverse, (&&), (++), (<), (==))

{- Note [Adjacency-vector Graph and certified Path witnesses]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A finite directed graph with @n@ vertices is represented as an adjacency vector
@Graph n = Vec [Fin n] n@. Every vertex index has type @Fin n@, so out-of-bounds
vertex indices are impossible by construction.

Because 'lookupVec' is certified, an edge witness @Edge g u v@ is simply
@Elem v (lookupVec u g)@. A directed path @Path g u v@ chains certified edges
from @u@ to @v@. Constructive BFS ('findPathGraph') returns an actual
@Path g src dst@ witness by carrying a verified prefix path alongside each
queued frontier vertex and lifting each adjacency entry through 'Elem'.
-}

-- | A directed graph on @n@ vertices indexed by @0 .. n-1@.
type Graph (n :: Nat) = Vec [Fin n] n

-- | Evidence that @(u, v)@ is a directed edge in graph @g@.
type Edge (g :: Graph n) (u :: Fin n) (v :: Fin n) = Elem v (lookupVec u g)

-- | A graph with @n@ vertices and no directed edges.
emptyGraph :: foreach (n :: Nat) -> Graph n
emptyGraph n = replicateVec @[Fin n] n []

-- | Enumerate all @n@ vertices in ascending order.
verticesGraph :: foreach (n :: Nat) -> [Fin n]
verticesGraph n = toListVec (tabulateVec n id)

-- | Read the outgoing adjacency list of vertex @u@.
neighborsGraph :: Fin n -> Graph n -> [Fin n]
neighborsGraph = lookupVec

-- | Insert a directed edge @(u, v)@ into graph @g@.
addEdgeGraph :: Fin n -> Fin n -> Graph n -> Graph n
addEdgeGraph u v = updateAtVec u (v :)

-- | Build a graph on @n@ vertices from a list of directed edges.
fromEdgesGraph :: foreach (n :: Nat) -> [(Fin n, Fin n)] -> Graph n
fromEdgesGraph n = foldr (\(u, v) acc -> addEdgeGraph u v acc) (emptyGraph n)

-- | List all directed edges @(u, v)@ in graph @g@.
edgesGraph :: foreach (n :: Nat) -> Graph n -> [(Fin n, Fin n)]
edgesGraph n g = concatMapEdges (verticesGraph n)
  where
    concatMapEdges :: [Fin n] -> [(Fin n, Fin n)]
    concatMapEdges [] = []
    concatMapEdges (u : us) = pairOut u (lookupVec u g) ++ concatMapEdges us

    pairOut :: Fin n -> [Fin n] -> [(Fin n, Fin n)]
    pairOut _ [] = []
    pairOut u (v : vs) = (u, v) : pairOut u vs

-- | Return the out-degree of vertex @u@.
outDegreeGraph :: Fin n -> Graph n -> Nat
outDegreeGraph u g = size (lookupVec u g)

-- | Compute the vector of in-degrees for all vertices in @g@.
inDegreesGraph :: foreach (n :: Nat) -> Graph n -> Vec Nat n
inDegreesGraph n g =
    foldr
        (\(_, v) degs -> updateAtVec v Succ degs)
        (replicateVec @Nat n Zero)
        (edgesGraph n g)

-- | Reverse the direction of every edge in graph @g@.
reverseGraph :: foreach (n :: Nat) -> Graph n -> Graph n
reverseGraph n g =
    foldr
        (\(u, v) acc -> addEdgeGraph v u acc)
        (emptyGraph n)
        (edgesGraph n g)

-- | A verified directed path from vertex @u@ to vertex @v@ in graph @g@.
data Path (g :: Graph n) (u :: Fin n) (v :: Fin n) where
    PathNil :: Path g u u
    PathCons ::
        forall {n :: Nat} {g :: Graph n} {u :: Fin n} {v :: Fin n}.
        foreach (w :: Fin n) ->
        !(Edge g u w) ->
        !(Path g w v) ->
        Path g u v

-- | Lift a single edge into a one-step directed path.
pathEdge ::
    forall {n :: Nat} {g :: Graph n} {u :: Fin n}.
    foreach (v :: Fin n) ->
    Edge g u v ->
    Path g u v
pathEdge v edge = PathCons v edge PathNil

-- | Concatenate two compatible directed paths.
pathAppend :: Path g u v -> Path g v w -> Path g u w
pathAppend PathNil q = q
pathAppend (PathCons mid edge rest) q = PathCons mid edge (pathAppend rest q)

-- | Append one outgoing edge to the end of a directed path.
pathSnoc ::
    forall {n :: Nat} {g :: Graph n} {u :: Fin n} {v :: Fin n}.
    foreach (w :: Fin n) ->
    Path g u v ->
    Edge g v w ->
    Path g u w
pathSnoc w PathNil edge = PathCons w edge PathNil
pathSnoc w (PathCons mid edge1 rest) edge2 = PathCons mid edge1 (pathSnoc w rest edge2)

-- | Count the number of edges in a directed path.
pathLength :: Path g u v -> Nat
pathLength PathNil = Zero
pathLength (PathCons _ _ rest) = Succ (pathLength rest)

-- | List all vertices visited by a directed path, starting from @u@.
pathVertices ::
    forall {n :: Nat} {g :: Graph n} {v :: Fin n}.
    foreach (u :: Fin n) ->
    Path g u v ->
    [Fin n]
pathVertices u PathNil = u : []
pathVertices u (PathCons w _ rest) = u : pathVertices w rest

-- | Internal BFS queue entry pairing a frontier vertex with its verified path.
data ReachEntry (n :: Nat) (g :: Graph n) (src :: Fin n) where
    MkReachEntry ::
        foreach (u :: Fin n) ->
        !(Path g src u) ->
        ReachEntry n g src

-- | Expand unvisited neighbors of @u@ and attach verified paths to each.
expandNeighbors ::
    forall {n :: Nat} {g :: Graph n} {src :: Fin n} {u :: Fin n}.
    foreach (xs :: [Fin n]) ->
    (forall {w :: Fin n}. Elem w xs -> Edge g u w) ->
    Path g src u ->
    Vec Bool n ->
    [ReachEntry n g src] ->
    (Vec Bool n, [ReachEntry n g src])
expandNeighbors [] _ _ vis acc = (vis, acc)
expandNeighbors (w : ws) liftElem pathToU vis acc =
    case lookupVec w vis of
        True -> expandNeighbors ws (\e -> liftElem (There e)) pathToU vis acc
        False ->
            let vis' = updateAtVec w (const True) vis
                edge = liftElem (Here Refl)
                entry = MkReachEntry w (pathSnoc w pathToU edge)
             in expandNeighbors ws (\e -> liftElem (There e)) pathToU vis' (entry : acc)

-- | Top-level BFS driver over a two-stack frontier queue of verified paths.
bfsPath ::
    forall {n :: Nat} {src :: Fin n}.
    foreach (g :: Graph n) ->
    foreach (dst :: Fin n) ->
    Vec Bool n ->
    [ReachEntry n g src] ->
    [ReachEntry n g src] ->
    Maybe (Path g src dst)
bfsPath _ _ _ [] [] = Nothing
bfsPath g dst vis [] back = bfsPath g dst vis (reverse back) []
bfsPath g dst vis (MkReachEntry u pathToU : front) back =
    case decEq u dst of
        Yes Refl -> Just pathToU
        No _ ->
            case expandNeighbors (lookupVec u g) id pathToU vis back of
                (vis', back') -> bfsPath g dst vis' front back'

{- | Breadth-first search from @src@ to @dst@, returning a verified shortest
directed path if @dst@ is reachable from @src@.
-}
findPathGraph ::
    foreach (n :: Nat) ->
    foreach (g :: Graph n) ->
    foreach (src :: Fin n) ->
    foreach (dst :: Fin n) ->
    Maybe (Path g src dst)
findPathGraph n g src dst =
    let vis0 = updateAtVec src (const True) (replicateVec @Bool n False)
     in bfsPath g dst vis0 (MkReachEntry src PathNil : []) []

{- | Compute the reachability mask of all vertices reachable from @src@
(including @src@ itself).
-}
reachableGraph :: foreach (n :: Nat) -> Graph n -> Fin n -> Vec Bool n
reachableGraph n g src =
    let vis0 = updateAtVec src (const True) (replicateVec @Bool n False)
     in go vis0 (src : []) []
  where
    go :: Vec Bool n -> [Fin n] -> [Fin n] -> Vec Bool n
    go vis [] [] = vis
    go vis [] back = go vis (reverse back) []
    go vis (u : front) back =
        case pushUnvisited (lookupVec u g) vis back of
            (vis', back') -> go vis' front back'

    pushUnvisited :: [Fin n] -> Vec Bool n -> [Fin n] -> (Vec Bool n, [Fin n])
    pushUnvisited [] vis acc = (vis, acc)
    pushUnvisited (w : ws) vis acc =
        case lookupVec w vis of
            True -> pushUnvisited ws vis acc
            False -> pushUnvisited ws (updateAtVec w (const True) vis) (w : acc)

{- | Compute a topological ordering of graph @g@ via Kahn's algorithm.
Returns 'Nothing' when @g@ contains a directed cycle.
-}
topSortGraph :: foreach (n :: Nat) -> Graph n -> Maybe [Fin n]
topSortGraph n g =
    let degs0 = inDegreesGraph n g
        ready0 = collectZero (verticesGraph n) degs0
     in kahn degs0 ready0 [] [] Zero
  where
    collectZero :: [Fin n] -> Vec Nat n -> [Fin n]
    collectZero [] _ = []
    collectZero (v : vs) degs =
        case lookupVec v degs of
            Zero -> v : collectZero vs degs
            Succ _ -> collectZero vs degs

    kahn :: Vec Nat n -> [Fin n] -> [Fin n] -> [Fin n] -> Nat -> Maybe [Fin n]
    kahn _ [] [] acc count =
        case count == n of
            True -> Just (reverse acc)
            False -> Nothing
    kahn degs [] back acc count = kahn degs (reverse back) [] acc count
    kahn degs (u : front) back acc count =
        case relaxNeighbors (lookupVec u g) degs back of
            (degs', back') -> kahn degs' front back' (u : acc) (Succ count)

    relaxNeighbors :: [Fin n] -> Vec Nat n -> [Fin n] -> (Vec Nat n, [Fin n])
    relaxNeighbors [] degs acc = (degs, acc)
    relaxNeighbors (w : ws) degs acc =
        case lookupVec w degs of
            Zero -> relaxNeighbors ws degs acc
            Succ Zero -> relaxNeighbors ws (updateAtVec w (const Zero) degs) (w : acc)
            Succ d -> relaxNeighbors ws (updateAtVec w (const d) degs) acc

-- | Return 'True' when graph @g@ contains at least one directed cycle.
hasCycleGraph :: foreach (n :: Nat) -> Graph n -> Bool
hasCycleGraph n g =
    case topSortGraph n g of
        Nothing -> True
        Just _ -> False

{- | Check whether a vertex list is a valid topological ordering of @g@:
every vertex appears once, and every directed edge @(u, v)@ places @u@
strictly before @v@.
-}
isValidTopOrder :: foreach (n :: Nat) -> Graph n -> [Fin n] -> Bool
isValidTopOrder n g order =
    size order == n
        && allDistinct order
        && checkEdges (edgesGraph n g)
  where
    allDistinct :: [Fin n] -> Bool
    allDistinct [] = True
    allDistinct (x : xs) = notElemFin x xs && allDistinct xs

    notElemFin :: Fin n -> [Fin n] -> Bool
    notElemFin _ [] = True
    notElemFin x (y : ys) =
        case x == y of
            True -> False
            False -> notElemFin x ys

    checkEdges :: [(Fin n, Fin n)] -> Bool
    checkEdges [] = True
    checkEdges ((u, v) : es) = precedes u v order && checkEdges es

    precedes :: Fin n -> Fin n -> [Fin n] -> Bool
    precedes _ _ [] = False
    precedes u v (x : xs) =
        case x == u of
            True -> elemFin v xs
            False ->
                case x == v of
                    True -> False
                    False -> precedes u v xs

    elemFin :: Fin n -> [Fin n] -> Bool
    elemFin _ [] = False
    elemFin target (y : ys) =
        case target == y of
            True -> True
            False -> elemFin target ys

{- | Compute the strongly connected components of graph @g@ via Kosaraju's
two-pass DFS algorithm, returned in topological order of the condensation DAG.
-}
sccGraph :: foreach (n :: Nat) -> Graph n -> [[Fin n]]
sccGraph n g =
    case finishAll (verticesGraph n) (replicateVec @Bool n False) [] of
        (_, finishOrder) ->
            let revG = reverseGraph n g
             in case collectAll revG finishOrder (replicateVec @Bool n False) [] of
                    (_, compsRev) -> reverse compsRev
  where
    finishAll :: [Fin n] -> Vec Bool n -> [Fin n] -> (Vec Bool n, [Fin n])
    finishAll [] vis acc = (vis, acc)
    finishAll (v : vs) vis acc =
        case lookupVec v vis of
            True -> finishAll vs vis acc
            False ->
                case dfsFinish v (updateAtVec v (const True) vis) acc of
                    (vis', acc') -> finishAll vs vis' acc'

    dfsFinish :: Fin n -> Vec Bool n -> [Fin n] -> (Vec Bool n, [Fin n])
    dfsFinish u vis acc =
        case visitList (lookupVec u g) vis acc of
            (vis', acc') -> (vis', u : acc')

    visitList :: [Fin n] -> Vec Bool n -> [Fin n] -> (Vec Bool n, [Fin n])
    visitList [] vis acc = (vis, acc)
    visitList (w : ws) vis acc =
        case lookupVec w vis of
            True -> visitList ws vis acc
            False ->
                case dfsFinish w (updateAtVec w (const True) vis) acc of
                    (vis', acc') -> visitList ws vis' acc'

    collectAll :: Graph n -> [Fin n] -> Vec Bool n -> [[Fin n]] -> (Vec Bool n, [[Fin n]])
    collectAll _ [] vis comps = (vis, comps)
    collectAll revG (v : vs) vis comps =
        case lookupVec v vis of
            True -> collectAll revG vs vis comps
            False ->
                case dfsComp revG v (updateAtVec v (const True) vis) [] of
                    (vis', comp) -> collectAll revG vs vis' (comp : comps)

    dfsComp :: Graph n -> Fin n -> Vec Bool n -> [Fin n] -> (Vec Bool n, [Fin n])
    dfsComp revG u vis comp = collectNeighbors revG (lookupVec u revG) vis (u : comp)

    collectNeighbors :: Graph n -> [Fin n] -> Vec Bool n -> [Fin n] -> (Vec Bool n, [Fin n])
    collectNeighbors _ [] vis comp = (vis, comp)
    collectNeighbors revG (w : ws) vis comp =
        case lookupVec w vis of
            True -> collectNeighbors revG ws vis comp
            False ->
                case dfsComp revG w (updateAtVec w (const True) vis) comp of
                    (vis', comp') -> collectNeighbors revG ws vis' comp'

-- | Proof that every outgoing neighbor @v@ of @u@ in @vs@ has strictly greater rank than @u@.
data EdgeRankOrdered (n :: Nat) (ranks :: Vec Nat n) (u :: Fin n) (vs :: [Fin n]) where
    EdgeRankNil :: EdgeRankOrdered n ranks u '[]
    EdgeRankCons ::
        forall {n :: Nat} {ranks :: Vec Nat n} {u :: Fin n} {v :: Fin n} {vs :: [Fin n]}.
        !(LTNat (lookupVec u ranks) (lookupVec v ranks)) ->
        !(EdgeRankOrdered n ranks u vs) ->
        EdgeRankOrdered n ranks u (v : vs)

lookupEdgeRank ::
    forall {n :: Nat} {ranks :: Vec Nat n} {u :: Fin n} {v :: Fin n} {vs :: [Fin n]}.
    EdgeRankOrdered n ranks u vs ->
    Elem v vs ->
    LTNat (lookupVec u ranks) (lookupVec v ranks)
lookupEdgeRank EdgeRankNil e = case e of {}
lookupEdgeRank (EdgeRankCons lt _) (Here Refl) = lt
lookupEdgeRank (EdgeRankCons _ rest) (There e) = lookupEdgeRank rest e

-- | Vertexwise proof that every outgoing adjacency list in @adjs@ respects @ranks@.
type SubRankOrdered ::
    forall (n :: Nat) ->
    Vec Nat n ->
    forall (k :: Nat) ->
    Sub Fin k n ->
    Vec [Fin n] k ->
    Type
data SubRankOrdered n ranks k verts adjs where
    SRONil :: forall {n :: Nat} {ranks :: Vec Nat n}. SubRankOrdered n ranks Zero 'SNil 'VNil
    SROCons ::
        forall {n :: Nat} {ranks :: Vec Nat n} {k :: Nat} {u :: Fin n} {us :: Sub Fin k n} {vs :: [Fin n]} {adjs :: Vec [Fin n] k}.
        !(EdgeRankOrdered n ranks u vs) ->
        !(SubRankOrdered n ranks k us adjs) ->
        SubRankOrdered n ranks (Succ k) ('SCons u us) ('VCons vs adjs)

lookupSubRank ::
    forall {n :: Nat} {ranks :: Vec Nat n} {k :: Nat} {verts :: Sub Fin k n} {adjs :: Vec [Fin n] k}.
    SubRankOrdered n ranks k verts adjs ->
    foreach (i :: Fin k) ->
    EdgeRankOrdered n ranks (lookupSub i verts) (lookupVec i adjs)
lookupSubRank (SROCons p _) FZ = p
lookupSubRank (SROCons _ rest) (FS i) = lookupSubRank rest i

-- | Verified topological-ordering witness certifying that graph @g@ is a DAG.
data TopOrder (n :: Nat) (g :: Graph n) where
    MkTopOrder ::
        forall {n :: Nat} {g :: Graph n}.
        [Fin n] ->
        foreach (ranks :: Vec Nat n) ->
        !(SubRankOrdered n ranks n (renToSub (IdThin n)) g) ->
        TopOrder n g

-- | Extract the topological vertex list from a verified 'TopOrder'.
topOrderList :: forall {n :: Nat} {g :: Graph n}. TopOrder n g -> [Fin n]
topOrderList (MkTopOrder ord _ _) = ord

-- | Every directed edge @(u, v)@ strictly increases rank under a verified 'TopOrder'.
topOrderEdgeLt ::
    forall {n :: Nat} {ranks :: Vec Nat n} {g :: Graph n}.
    foreach (n' :: Nat) ->
    n' :~: n ->
    SubRankOrdered n ranks n (renToSub (IdThin n)) g ->
    foreach (u :: Fin n) ->
    foreach (v :: Fin n) ->
    Edge g u v ->
    LTNat (lookupVec u ranks) (lookupVec v ranks)
topOrderEdgeLt n Refl proof u _ edge =
    case lookupIdFinSub n u of
        Refl -> lookupEdgeRank (lookupSubRank proof u) edge

-- | Every directed path from @u@ to @v@ is non-decreasing in rank under a verified 'TopOrder'.
topOrderPathLe ::
    forall {n :: Nat} {g :: Graph n}.
    foreach (n' :: Nat) ->
    n' :~: n ->
    foreach (ranks :: Vec Nat n) ->
    SubRankOrdered n ranks n (renToSub (IdThin n)) g ->
    foreach (u :: Fin n) ->
    foreach (v :: Fin n) ->
    Path g u v ->
    LE (lookupVec u ranks) (lookupVec v ranks)
topOrderPathLe n Refl ranks proof u v p = case p of
    PathNil -> case Reveal (lookupVec u ranks) Refl of
        Reveal ru Refl -> leRefl ru
    PathCons w edge rest ->
        leTrans
            (ltToLe (topOrderEdgeLt n Refl proof u w edge))
            (topOrderPathLe n Refl ranks proof w v rest)

-- | Any graph with a verified 'TopOrder' has no directed cycle through any edge @(u, v)@.
topOrderNoCycle ::
    foreach (n :: Nat) ->
    forall {g :: Graph n}.
    TopOrder n g ->
    foreach (u :: Fin n) ->
    foreach (v :: Fin n) ->
    Edge g u v ->
    Not (Path g v u)
topOrderNoCycle n (MkTopOrder _ ranks proof) u v edge backPath =
    ltIrrefl
        ( ltLeTrans
            (topOrderEdgeLt n Refl proof u v edge)
            (topOrderPathLe n Refl ranks proof v u backPath)
        )

checkNeighborsRank ::
    forall {n :: Nat}.
    foreach (ranks :: Vec Nat n) ->
    foreach (u :: Fin n) ->
    foreach (vs :: [Fin n]) ->
    Maybe (EdgeRankOrdered n ranks u vs)
checkNeighborsRank _ _ [] = Just EdgeRankNil
checkNeighborsRank ranks u (v : vs) =
    case Reveal (lookupVec u ranks) Refl of
        Reveal ru Refl ->
            case Reveal (lookupVec v ranks) Refl of
                Reveal rv Refl ->
                    case decLE (Succ ru) rv of
                        No _ -> Nothing
                        Yes lt -> case checkNeighborsRank ranks u vs of
                            Nothing -> Nothing
                            Just rest -> Just (EdgeRankCons lt rest)

checkSubRank ::
    forall {n :: Nat} {k :: Nat}.
    foreach (ranks :: Vec Nat n) ->
    foreach (verts :: Sub Fin k n) ->
    foreach (adjs :: Vec [Fin n] k) ->
    Maybe (SubRankOrdered n ranks k verts adjs)
checkSubRank ranks verts adjs = case verts of
    SNil -> case adjs of
        VNil -> Just SRONil
    SCons u us -> case adjs of
        VCons vs adjs' ->
            case checkNeighborsRank ranks u vs of
                Nothing -> Nothing
                Just p -> case checkSubRank ranks us adjs' of
                    Nothing -> Nothing
                    Just rest -> Just (SROCons p rest)

assignOrderRanks :: foreach (n :: Nat) -> [Fin n] -> Vec Nat n
assignOrderRanks n = go Zero (replicateVec @Nat n Zero)
  where
    go :: Nat -> Vec Nat n -> [Fin n] -> Vec Nat n
    go _ acc [] = acc
    go idx acc (v : vs) = go (Succ idx) (updateAtVec v (const idx) acc) vs

{- | Run Kahn's topological sort and constructively verify both that the vertex
list is a valid permutation topological order ('isValidTopOrder') and that every
edge in @g@ strictly increases rank, returning an abstract certified 'TopOrder'
DAG witness.
-}
topSortGraphCertified ::
    foreach (n :: Nat) ->
    foreach (g :: Graph n) ->
    Maybe (TopOrder n g)
topSortGraphCertified n g =
    case topSortGraph n g of
        Nothing -> Nothing
        Just ord ->
            case isValidTopOrder n g ord of
                False -> Nothing
                True ->
                    case assignOrderRanks n ord of
                        ranks -> case idThinReveal n of
                            Reveal th Refl ->
                                case checkSubRank ranks (renToSub th) g of
                                    Nothing -> Nothing
                                    Just proof -> Just (MkTopOrder ord ranks proof)

-- | Verified condensation DAG of the strongly connected components of a graph on @n@ vertices.
data SccCondensation (n :: Nat) where
    MkSccCondensation ::
        forall {n :: Nat}.
        foreach (k :: Nat) ->
        !(Vec [Fin n] k) ->
        !(Vec (Fin k) n) ->
        foreach (condGraph :: Graph k) ->
        !(TopOrder k condGraph) ->
        SccCondensation n

{- | Compute Kosaraju's strongly connected components together with the
component assignment vector, the condensation graph, and a verified
'TopOrder' proving the condensation graph is a DAG.
-}
sccCondensationGraph :: foreach (n :: Nat) -> Graph n -> Maybe (SccCondensation n)
sccCondensationGraph n g =
    let sccs = sccGraph n g
     in case Reveal (size sccs) Refl of
            Reveal k Refl ->
                case k of
                    Zero ->
                        case n of
                            Zero ->
                                case emptyGraph Zero of
                                    cg -> case topSortGraphCertified Zero cg of
                                        Nothing -> Nothing
                                        Just topOrd -> Just (MkSccCondensation Zero VNil VNil cg topOrd)
                            Succ _ -> Nothing
                    Succ k' ->
                        let comps = fromListVec sccs
                            compOf = buildCompOf id comps (replicateVec @(Fin (Succ k')) n FZ)
                            cg0 = buildCondEdges (edgesGraph n g) compOf (emptyGraph (Succ k'))
                         in case cg0 of
                                cg -> case topSortGraphCertified (Succ k') cg of
                                    Nothing -> Nothing
                                    Just topOrd -> Just (MkSccCondensation (Succ k') comps compOf cg topOrd)
  where
    buildCompOf ::
        forall {k :: Nat} {m :: Nat}.
        (Fin m -> Fin k) ->
        Vec [Fin n] m ->
        Vec (Fin k) n ->
        Vec (Fin k) n
    buildCompOf _ VNil acc = acc
    buildCompOf embed (VCons vs rest) acc =
        buildCompOf (\i -> embed (FS i)) rest (markAll (embed FZ) vs acc)

    markAll :: forall {k :: Nat}. Fin k -> [Fin n] -> Vec (Fin k) n -> Vec (Fin k) n
    markAll _ [] v = v
    markAll c (u : us) v = markAll c us (updateAtVec u (const c) v)

    buildCondEdges :: forall {k :: Nat}. [(Fin n, Fin n)] -> Vec (Fin k) n -> Graph k -> Graph k
    buildCondEdges [] _ acc = acc
    buildCondEdges ((u, v) : es) compOf acc =
        let cu = lookupVec u compOf
            cv = lookupVec v compOf
         in case decEq cu cv of
                Yes _ -> buildCondEdges es compOf acc
                No _ ->
                    case elemFinList cv (lookupVec cu acc) of
                        True -> buildCondEdges es compOf acc
                        False -> buildCondEdges es compOf (addEdgeGraph cu cv acc)

    elemFinList :: forall {k :: Nat}. Fin k -> [Fin k] -> Bool
    elemFinList _ [] = False
    elemFinList x (y : ys) =
        case x == y of
            True -> True
            False -> elemFinList x ys

-- | An edge-labeled directed graph on @n@ vertices with edge labels of type @e@.
type LabeledGraph (n :: Nat) (e :: Type) = Vec [(Fin n, e)] n

-- | Evidence that @(u, v)@ is a directed edge with label @lbl@ in @g@.
type LabeledEdge (g :: LabeledGraph n e) (u :: Fin n) (v :: Fin n) (lbl :: e) =
    Elem '(v, lbl) (lookupVec u g)

-- | An empty edge-labeled graph on @n@ vertices with no edges.
emptyLabeledGraph :: forall e. foreach (n :: Nat) -> LabeledGraph n e
emptyLabeledGraph n = replicateVec @[(Fin n, e)] n []

-- | Insert a labeled directed edge @(u, v, lbl)@ into @g@.
addLabeledEdge :: forall {n :: Nat} {e}. Fin n -> Fin n -> e -> LabeledGraph n e -> LabeledGraph n e
addLabeledEdge u v lbl = updateAtVec u ((v, lbl) :)

-- | Insert a symmetric pair of labeled edges @(u, v, fwd)@ and @(v, u, bwd)@.
addSymLabeledEdge ::
    forall {n :: Nat} {e}.
    Fin n ->
    Fin n ->
    e ->
    e ->
    LabeledGraph n e ->
    LabeledGraph n e
addSymLabeledEdge u v fwd bwd g = addLabeledEdge v u bwd (addLabeledEdge u v fwd g)

-- | Build a labeled graph on @n@ vertices from a list of @(u, v, lbl)@ triples.
fromLabeledEdges :: forall e. foreach (n :: Nat) -> [(Fin n, Fin n, e)] -> LabeledGraph n e
fromLabeledEdges n = foldr (\(u, v, lbl) acc -> addLabeledEdge u v lbl acc) (emptyLabeledGraph n)

-- | A verified edge-labeled directed path from @u@ to @v@ in @g@.
data LabeledPath (g :: LabeledGraph n e) (u :: Fin n) (v :: Fin n) where
    LPathNil :: LabeledPath g u u
    LPathCons ::
        forall {n :: Nat} {e} {g :: LabeledGraph n e} {u :: Fin n} {v :: Fin n}.
        foreach (mid :: Fin n) ->
        foreach (lbl :: e) ->
        !(LabeledEdge g u mid lbl) ->
        !(LabeledPath g mid v) ->
        LabeledPath g u v

-- | Lift a single labeled edge into a one-step 'LabeledPath'.
lPathEdge ::
    forall {n :: Nat} {e} {g :: LabeledGraph n e} {u :: Fin n}.
    foreach (v :: Fin n) ->
    foreach (lbl :: e) ->
    LabeledEdge g u v lbl ->
    LabeledPath g u v
lPathEdge v lbl edge = LPathCons v lbl edge LPathNil

-- | Concatenate two compatible edge-labeled paths.
lPathAppend :: LabeledPath g u v -> LabeledPath g v w -> LabeledPath g u w
lPathAppend LPathNil q = q
lPathAppend (LPathCons mid lbl edge rest) q = LPathCons mid lbl edge (lPathAppend rest q)

-- | Append one outgoing labeled edge to the end of a 'LabeledPath'.
lPathSnoc ::
    forall {n :: Nat} {e} {g :: LabeledGraph n e} {u :: Fin n} {v :: Fin n}.
    foreach (next :: Fin n) ->
    foreach (lbl :: e) ->
    LabeledPath g u v ->
    LabeledEdge g v next lbl ->
    LabeledPath g u next
lPathSnoc next lbl LPathNil edge = LPathCons next lbl edge LPathNil
lPathSnoc next lbl (LPathCons mid lbl1 edge1 rest) edge2 =
    LPathCons mid lbl1 edge1 (lPathSnoc next lbl rest edge2)

-- | Count the number of edges in a 'LabeledPath'.
lPathLength :: LabeledPath g u v -> Nat
lPathLength LPathNil = Zero
lPathLength (LPathCons _ _ _ rest) = Succ (lPathLength rest)

-- | List all vertices visited by a 'LabeledPath', starting from @u@.
lPathVertices ::
    forall {n :: Nat} {e} {g :: LabeledGraph n e} {v :: Fin n}.
    foreach (u :: Fin n) ->
    LabeledPath g u v ->
    [Fin n]
lPathVertices u LPathNil = u : []
lPathVertices u (LPathCons mid _ _ rest) = u : lPathVertices mid rest

-- | Collect the edge labels traversed along a 'LabeledPath' in order.
lPathLabels :: forall {n :: Nat} {e} {g :: LabeledGraph n e} {u :: Fin n} {v :: Fin n}. LabeledPath g u v -> [e]
lPathLabels LPathNil = []
lPathLabels (LPathCons _ lbl _ rest) = lbl : lPathLabels rest

{- | Fold a verified 'LabeledPath' into any reflexive-transitive relation @r@
given an edge interpreter. Useful for turning BFS search into transitivity
proofs.
-}
foldLabeledPath ::
    forall {n :: Nat} {e} {g :: LabeledGraph n e} {r :: Fin n -> Fin n -> Type} {v :: Fin n}.
    (forall {x :: Fin n}. r x x) ->
    (forall {x :: Fin n} {y :: Fin n} {z :: Fin n}. r x y -> r y z -> r x z) ->
    (foreach (x :: Fin n) -> foreach (y :: Fin n) -> foreach (lbl :: e) -> LabeledEdge g x y lbl -> r x y) ->
    foreach (u :: Fin n) ->
    LabeledPath g u v ->
    r u v
foldLabeledPath reflR _ _ _ LPathNil = reflR
foldLabeledPath reflR transR interp u (LPathCons mid lbl edge rest) =
    transR (interp u mid lbl edge) (foldLabeledPath reflR transR interp mid rest)

-- | Internal BFS frontier entry for edge-labeled graphs.
data LReachEntry (n :: Nat) (e :: Type) (g :: LabeledGraph n e) (src :: Fin n) where
    MkLReachEntry ::
        foreach (u :: Fin n) ->
        !(LabeledPath g src u) ->
        LReachEntry n e g src

expandLabeledNeighbors ::
    forall {n :: Nat} {e} {g :: LabeledGraph n e} {src :: Fin n} {u :: Fin n}.
    foreach (xs :: [(Fin n, e)]) ->
    (forall {w :: Fin n} {lbl :: e}. Elem '(w, lbl) xs -> LabeledEdge g u w lbl) ->
    LabeledPath g src u ->
    Vec Bool n ->
    [LReachEntry n e g src] ->
    (Vec Bool n, [LReachEntry n e g src])
expandLabeledNeighbors [] _ _ vis acc = (vis, acc)
expandLabeledNeighbors ((w, lbl) : ws) liftElem pathToU vis acc =
    case lookupVec w vis of
        True -> expandLabeledNeighbors ws (\ed -> liftElem (There ed)) pathToU vis acc
        False ->
            let vis' = updateAtVec w (const True) vis
                edge = liftElem (Here Refl)
                entry = MkLReachEntry w (lPathSnoc w lbl pathToU edge)
             in expandLabeledNeighbors ws (\ed -> liftElem (There ed)) pathToU vis' (entry : acc)

bfsLabeledPath ::
    forall {n :: Nat} {e} {src :: Fin n}.
    foreach (g :: LabeledGraph n e) ->
    foreach (dst :: Fin n) ->
    Vec Bool n ->
    [LReachEntry n e g src] ->
    [LReachEntry n e g src] ->
    Maybe (LabeledPath g src dst)
bfsLabeledPath _ _ _ [] [] = Nothing
bfsLabeledPath g dst vis [] back = bfsLabeledPath g dst vis (reverse back) []
bfsLabeledPath g dst vis (MkLReachEntry u pathToU : front) back =
    case decEq u dst of
        Yes Refl -> Just pathToU
        No _ ->
            case expandLabeledNeighbors (lookupVec u g) id pathToU vis back of
                (vis', back') -> bfsLabeledPath g dst vis' front back'

{- | Breadth-first search on an edge-labeled directed graph from @src@ to @dst@,
returning a verified shortest 'LabeledPath' carrying every traversed edge label.
-}
findLabeledPath ::
    forall e.
    foreach (n :: Nat) ->
    foreach (g :: LabeledGraph n e) ->
    foreach (src :: Fin n) ->
    foreach (dst :: Fin n) ->
    Maybe (LabeledPath g src dst)
findLabeledPath n g src dst =
    let vis0 = updateAtVec src (const True) (replicateVec @Bool n False)
     in bfsLabeledPath g dst vis0 (MkLReachEntry src LPathNil : []) []

-- | A weighted directed graph on @n@ vertices with non-negative 'Nat' edge weights.
type WeightedGraph (n :: Nat) = Vec [(Fin n, Nat)] n

-- | Evidence that @(u, v)@ is a directed edge with weight @w@ in @g@.
type WeightedEdge (g :: WeightedGraph n) (u :: Fin n) (v :: Fin n) (w :: Nat) =
    Elem '(v, w) (lookupVec u g)

-- | An empty weighted graph on @n@ vertices with no edges.
emptyWeightedGraph :: foreach (n :: Nat) -> WeightedGraph n
emptyWeightedGraph n = replicateVec @[(Fin n, Nat)] n []

-- | Insert a weighted directed edge @(u, v, w)@ into weighted graph @g@.
addWeightedEdge :: Fin n -> Fin n -> Nat -> WeightedGraph n -> WeightedGraph n
addWeightedEdge u v w = updateAtVec u ((v, w) :)

-- | Build a weighted graph on @n@ vertices from a list of @(u, v, weight)@ triples.
fromWeightedEdges :: foreach (n :: Nat) -> [(Fin n, Fin n, Nat)] -> WeightedGraph n
fromWeightedEdges n = foldr (\(u, v, w) acc -> addWeightedEdge u v w acc) (emptyWeightedGraph n)

-- | A verified weighted directed path from @u@ to @v@ in weighted graph @g@.
data WeightedPath (g :: WeightedGraph n) (u :: Fin n) (v :: Fin n) where
    WPathNil :: WeightedPath g u u
    WPathCons ::
        forall {n :: Nat} {g :: WeightedGraph n} {u :: Fin n} {v :: Fin n}.
        foreach (mid :: Fin n) ->
        foreach (w :: Nat) ->
        !(WeightedEdge g u mid w) ->
        !(WeightedPath g mid v) ->
        WeightedPath g u v

-- | Append one outgoing weighted edge to the end of a verified weighted path.
wPathSnoc ::
    forall {n :: Nat} {g :: WeightedGraph n} {u :: Fin n} {v :: Fin n}.
    foreach (next :: Fin n) ->
    foreach (w :: Nat) ->
    WeightedPath g u v ->
    WeightedEdge g v next w ->
    WeightedPath g u next
wPathSnoc next w WPathNil edge = WPathCons next w edge WPathNil
wPathSnoc next w (WPathCons mid w1 edge1 rest) edge2 =
    WPathCons mid w1 edge1 (wPathSnoc next w rest edge2)

-- | Sum the edge weights along a verified weighted path.
wPathCost :: WeightedPath g u v -> Nat
wPathCost WPathNil = Zero
wPathCost (WPathCons _ w _ rest) = plus w (wPathCost rest)

-- | List all vertices visited by a verified weighted path, starting from @u@.
wPathVertices ::
    forall {n :: Nat} {g :: WeightedGraph n} {v :: Fin n}.
    foreach (u :: Fin n) ->
    WeightedPath g u v ->
    [Fin n]
wPathVertices u WPathNil = u : []
wPathVertices u (WPathCons mid _ _ rest) = u : wPathVertices mid rest

-- | Internal Dijkstra frontier entry pairing cost, vertex, and verified path.
data WReachEntry (n :: Nat) (g :: WeightedGraph n) (src :: Fin n) where
    MkWReachEntry ::
        !Nat ->
        foreach (u :: Fin n) ->
        !(WeightedPath g src u) ->
        WReachEntry n g src

-- | Extract the minimum-cost entry from a non-empty Dijkstra frontier.
extractMinWEntry ::
    [WReachEntry n g src] ->
    Maybe (WReachEntry n g src, [WReachEntry n g src])
extractMinWEntry [] = Nothing
extractMinWEntry (first : rest) = Just (go first [] rest)
  where
    go ::
        WReachEntry n g src ->
        [WReachEntry n g src] ->
        [WReachEntry n g src] ->
        (WReachEntry n g src, [WReachEntry n g src])
    go best acc [] = (best, acc)
    go best@(MkWReachEntry bestCost _ _) acc (cur@(MkWReachEntry curCost _ _) : xs) =
        case curCost < bestCost of
            True -> go cur (best : acc) xs
            False -> go best (cur : acc) xs

-- | Relax outgoing weighted edges of @u@ and attach verified paths to improved neighbors.
relaxWeightedNeighbors ::
    forall {n :: Nat} {g :: WeightedGraph n} {src :: Fin n} {u :: Fin n}.
    Nat ->
    foreach (xs :: [(Fin n, Nat)]) ->
    (forall {v :: Fin n} {w :: Nat}. Elem '(v, w) xs -> WeightedEdge g u v w) ->
    WeightedPath g src u ->
    Vec Bool n ->
    Vec (Maybe Nat) n ->
    [WReachEntry n g src] ->
    (Vec (Maybe Nat) n, [WReachEntry n g src])
relaxWeightedNeighbors _ [] _ _ _ dists frontier = (dists, frontier)
relaxWeightedNeighbors cost ((v, w) : rest) liftElem pathToU settled dists frontier =
    case lookupVec v settled of
        True -> relaxWeightedNeighbors cost rest (\e -> liftElem (There e)) pathToU settled dists frontier
        False ->
            let candCost = plus cost w
                improved = case lookupVec v dists of
                    Nothing -> True
                    Just oldCost -> candCost < oldCost
             in case improved of
                    False ->
                        relaxWeightedNeighbors cost rest (\e -> liftElem (There e)) pathToU settled dists frontier
                    True ->
                        let dists' = updateAtVec v (const (Just candCost)) dists
                            edge = liftElem (Here Refl)
                            entry = MkWReachEntry candCost v (wPathSnoc v w pathToU edge)
                         in relaxWeightedNeighbors cost rest (\e -> liftElem (There e)) pathToU settled dists' (entry : frontier)

-- | Top-level Dijkstra loop over settled mask, distance vector, and frontier entries.
dijkstraLoop ::
    forall {n :: Nat} {src :: Fin n}.
    foreach (g :: WeightedGraph n) ->
    foreach (dst :: Fin n) ->
    Vec Bool n ->
    Vec (Maybe Nat) n ->
    [WReachEntry n g src] ->
    Maybe (WeightedPath g src dst)
dijkstraLoop g dst settled dists frontier =
    case extractMinWEntry frontier of
        Nothing -> Nothing
        Just (MkWReachEntry cost u pathToU, restFrontier) ->
            case lookupVec u settled of
                True -> dijkstraLoop g dst settled dists restFrontier
                False ->
                    case decEq u dst of
                        Yes Refl -> Just pathToU
                        No _ ->
                            let settled' = updateAtVec u (const True) settled
                             in case relaxWeightedNeighbors cost (lookupVec u g) id pathToU settled' dists restFrontier of
                                    (dists', frontier') -> dijkstraLoop g dst settled' dists' frontier'

{- | Constructive Dijkstra shortest-path search on a weighted directed graph
with non-negative 'Nat' weights, returning a verified minimum-cost
'WeightedPath' from @src@ to @dst@ if reachable.
-}
dijkstraGraph ::
    foreach (n :: Nat) ->
    foreach (g :: WeightedGraph n) ->
    foreach (src :: Fin n) ->
    foreach (dst :: Fin n) ->
    Maybe (WeightedPath g src dst)
dijkstraGraph n g src dst =
    let settled0 = replicateVec @Bool n False
        dists0 = updateAtVec src (const (Just Zero)) (replicateVec @(Maybe Nat) n Nothing)
     in dijkstraLoop g dst settled0 dists0 (MkWReachEntry Zero src WPathNil : [])
