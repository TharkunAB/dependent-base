{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Vertex-count-indexed finite directed graphs ('Graph'), verified directed
path witnesses ('Path'), constructive shortest-path BFS ('findPathGraph'),
reachability ('reachableGraph'), Kahn topological sorting ('topSortGraph'),
Kosaraju strongly connected components ('sccGraph'), and weighted graphs
with constructive Dijkstra shortest paths ('WeightedGraph', 'WeightedPath',
'dijkstraGraph').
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
import Data.Decision (Dec (..), DecEq (..))
import Data.Fin.Dependent (Fin (..))
import Data.List.Dependent (size)
import Data.List.Dependent.All (Any (..), Elem)
import Data.Nat.Dependent (Nat (..), plus)
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (
    Vec (..),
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
