{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Vertex-count-indexed finite directed graphs ('Graph'), verified directed
path witnesses ('Path'), constructive shortest-path BFS ('findPathGraph'),
reachability ('reachableGraph'), and Kahn topological sorting ('topSortGraph').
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

    -- * Graph traversal and topological sort
    findPathGraph,
    reachableGraph,
    topSortGraph,
    hasCycleGraph,
    isValidTopOrder,
) where

import Data.Bool.Dependent (Bool (..))
import Data.Decision (Dec (..), DecEq (..))
import Data.Fin.Dependent (Fin (..))
import Data.List.Dependent (size)
import Data.List.Dependent.All (Any (..), Elem)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (
    Vec (..),
    lookupVec (..),
    replicateVec,
    tabulateVec,
    toListVec,
    updateAtVec,
 )
import Prelude (Maybe (..), const, foldr, id, reverse, (&&), (++), (==))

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
