{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

module Main (main) where

import Control.Exception (ErrorCall, evaluate, try)
import Data.Bool.Dependent (Bool (..), not (..), (&&))
import Data.Decision (Dec (..), DecEq (..))
import Data.Deque.Dependent qualified as Dq
import Data.Fin.Dependent (Fin (..))
import Data.Function.Dependent ((.))
import Data.Graph.Dependent qualified as Graph
import Data.Heap.Dependent qualified as Heap
import Data.IntMap.Dependent qualified as IM
import Data.IntSet.Dependent qualified as IS
import Data.List.Dependent (size)
import Data.List.Sorted.Dependent (
    Perm,
    Sorted,
    SortedList,
    decSorted,
    insertSort (..),
    insertSortPerm,
    insertSortSorted,
    insertSortedList,
    permRefl,
    permSym,
 )
import Data.Map.Dependent qualified as M
import Data.Nat.Dependent (LE (..), Nat (..), compareNat (..), plus (..))
import Data.NatMap.Dependent qualified as NM
import Data.NatSet.Dependent qualified as NS
import Data.Queue.Dependent qualified as Q
import Data.Relation.Dependent (natIsTotalOrder)
import Data.Sequence.Dependent qualified as Seq
import Data.Set.Dependent qualified as S
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Tree.AVL.Dependent qualified as AVL
import Data.Tree.BST.Dependent (
    Ext (..),
    PlainBST (..),
    insertPlain (..),
    lookupPlain (..),
    lookupPlainEmpty,
    lookupPlainInsertOther,
    lookupPlainInsertSame,
 )
import Data.Tree.BST.Dependent qualified as BST
import Data.Tree.Dependent (
    AllTree,
    AnyTree,
    Tree (..),
    decAllTree,
    decAnyTree,
    flattenTree (..),
    mapTree,
    mapTreeCompose,
    mapTreeId,
    sizeFlattenTree,
    sizeMapTree,
    sizeTree (..),
 )
import Data.Tree.RedBlack.Dependent qualified as RB
import Data.Trie.Dependent qualified as Trie
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), lookupVec)
import Prelude (Either (..), IO, Int, Maybe (..), String, error, id, maxBound, minBound, negate, pure, putStrLn, (+), (<>), (==))
import StreamLaws (streamLaws)

assertBool :: String -> Bool -> IO ()
assertBool _ True = pure ()
assertBool label False = error ("Assertion failed: " <> label)

assertThrowsStrict :: String -> a -> IO ()
assertThrowsStrict label thunk = do
    res <- try @ErrorCall (evaluate thunk)
    case res of
        Left _ -> pure ()
        Right _ -> error ("Expected strict constructor bang to fire: " <> label)

type SampleNats = (3 :: Nat) : (1 :: Nat) : (2 :: Nat) : (1 :: Nat) : '[]

-- | Certified sortedness and permutation witnesses for insertion sort on Nat.
sortedExample :: Sorted compareNat (insertSort compareNat SampleNats)
sortedExample = insertSortSorted compareNat natIsTotalOrder (3 : 1 : 2 : 1 : [])

permExample :: Perm SampleNats (insertSort compareNat SampleNats)
permExample = insertSortPerm compareNat (3 : 1 : 2 : 1 : [])

permSymExample :: Perm (insertSort compareNat SampleNats) SampleNats
permSymExample = permSym permExample

permReflExample :: Perm ((1 :: Nat) : (2 :: Nat) : '[]) ((1 :: Nat) : (2 :: Nat) : '[])
permReflExample = permRefl (1 : 2 : [])

-- | Functional lookup specification laws on PlainBST.
plainEmptyLaw :: lookupPlain compareNat (2 :: Nat) (PLeaf :: PlainBST Nat Bool) :~: Nothing
plainEmptyLaw = lookupPlainEmpty compareNat 2

plainSameLaw ::
    lookupPlain compareNat (2 :: Nat) (insertPlain compareNat 2 True (insertPlain compareNat 1 False PLeaf))
        :~: Just True
plainSameLaw =
    lookupPlainInsertSame compareNat natIsTotalOrder 2 True (insertPlain compareNat 1 False PLeaf)

plainOtherLaw ::
    lookupPlain compareNat (1 :: Nat) (insertPlain compareNat 3 True (insertPlain compareNat 1 False PLeaf))
        :~: lookupPlain compareNat 1 (insertPlain compareNat 1 False PLeaf)
plainOtherLaw =
    lookupPlainInsertOther
        compareNat
        natIsTotalOrder
        1
        3
        (\case {})
        True
        (insertPlain compareNat 1 False PLeaf)

-- | Sample rose tree for runtime and type-level checks.
sampleTree :: Tree Nat
sampleTree = Node 1 (Node 2 [] : Node 3 (Node 4 [] : []) : [])

treeSizeLaw ::
    sizeTree ('Node (1 :: Nat) ('Node (2 :: Nat) '[] : 'Node (3 :: Nat) ('Node (4 :: Nat) '[] : '[]) : '[]))
        :~: 4
treeSizeLaw = Refl

treeFlattenLaw ::
    foreach (t :: Tree Nat) ->
    size (flattenTree t) :~: sizeTree t
treeFlattenLaw = sizeFlattenTree

treeMapIdLaw :: foreach (t :: Tree Nat) -> mapTree id t :~: t
treeMapIdLaw = mapTreeId

treeMapComposeLaw ::
    foreach (t :: Tree Nat) ->
    mapTree (plus 1 . plus 2) t :~: mapTree (plus 1) (mapTree (plus 2) t)
treeMapComposeLaw = mapTreeCompose (plus 1) (plus 2)

treeSizeMapLaw ::
    foreach (t :: Tree Nat) ->
    sizeTree (mapTree (plus 1) t) :~: sizeTree t
treeSizeMapLaw = sizeMapTree (plus 1)

-- | Predicate check: all nodes equal to 1 vs some node equal to 4.
allOneDec :: foreach (t :: Tree Nat) -> Dec (AllTree ((:~:) (1 :: Nat)) t)
allOneDec = decAllTree (decEq (1 :: Nat))

anyFourDec :: foreach (t :: Tree Nat) -> Dec (AnyTree ((:~:) (4 :: Nat)) t)
anyFourDec = decAnyTree (decEq (4 :: Nat))

main :: IO ()
main = do
    -- Exercise sorted list witnesses and decision procedure
    case (sortedExample, permExample, permSymExample, permReflExample) of
        (_, _, _, _) -> pure ()
    assertBool "insertSort result" (insertSort compareNat (3 : 1 : 2 : 1 : []) == (1 : 1 : 2 : 3 : []))
    case decSorted compareNat (1 : 2 : 2 : 5 : []) of
        Yes _ -> pure ()
        No _ -> error "expected sorted"
    case decSorted compareNat (3 : 1 : []) of
        No _ -> pure ()
        Yes _ -> error "expected unsorted"
    let sl0 :: SortedList compareNat
        sl0 = Pair (insertSort compareNat ((1 :: Nat) : (3 :: Nat) : [])) (insertSortSorted compareNat natIsTotalOrder ((1 :: Nat) : (3 :: Nat) : []))
    case insertSortedList compareNat natIsTotalOrder 2 sl0 of
        Pair xs _ -> assertBool "insertSortedList" (xs == (1 : 2 : 3 : []))

    -- Exercise PlainBST laws
    case (plainEmptyLaw, plainSameLaw, plainOtherLaw) of
        (Refl, Refl, Refl) -> pure ()

    -- Exercise Map
    let m0 = M.fromList compareNat natIsTotalOrder ((3, False) : (1, True) : (2, False) : (3, True) : [])
    assertBool "map not null" (case M.null m0 of False -> True; True -> False)
    assertBool "map size" (M.size m0 == 3)
    assertBool "map lookup 1" (M.lookup compareNat 1 m0 == Just True)
    assertBool "map lookup 2" (M.lookup compareNat 2 m0 == Just False)
    assertBool "map lookup 3 updated" (M.lookup compareNat 3 m0 == Just True)
    assertBool "map lookup 4 absent" (M.lookup compareNat 4 m0 == Nothing)
    assertBool "map member 2" (M.member compareNat 2 m0)
    assertBool "map toAscList" (M.toAscList m0 == ((1, True) : (2, False) : (3, True) : []))
    let m1 = M.mapValues (\b -> case b of True -> (1 :: Nat); False -> 0) m0
    assertBool "mapValues lookup 1" (M.lookup compareNat 1 m1 == Just 1)
    assertBool "mapValues lookup 2" (M.lookup compareNat 2 m1 == Just 0)

    -- Exercise Set
    let s0 = S.fromList compareNat natIsTotalOrder (4 : 1 : 3 : 1 : 2 : [])
    assertBool "set size" (S.size s0 == 4)
    assertBool "set member 3" (S.member compareNat 3 s0)
    assertBool "set member 5 absent" (case S.member compareNat 5 s0 of False -> True; True -> False)
    assertBool "set toAscList" (S.toAscList s0 == (1 : 2 : 3 : 4 : []))

    -- Exercise Tree laws and predicates
    case (treeSizeLaw, treeFlattenLaw sampleTree, treeMapIdLaw sampleTree, treeMapComposeLaw sampleTree, treeSizeMapLaw sampleTree) of
        (Refl, Refl, Refl, Refl, Refl) -> pure ()
    assertBool "flattenTree" (flattenTree sampleTree == (1 : 2 : 3 : 4 : []))
    case allOneDec sampleTree of
        No _ -> pure ()
        Yes _ -> error "expected not all 1"
    case anyFourDec sampleTree of
        Yes _ -> pure ()
        No _ -> error "expected any 4"

    -- Exercise AVL balanced map (ascending, descending, and zigzag insertions triggering LL/LR/RL/RR)
    let avlAsc =
            AVL.fromListAVLMap
                compareNat
                natIsTotalOrder
                ((1, True) : (2, False) : (3, True) : (4, False) : (5, True) : (6, False) : (7, True) : [])
    assertBool "avlAsc size" (AVL.sizeAVLMap avlAsc == 7)
    assertBool "avlAsc height <= 3" (AVL.heightAVLMap avlAsc == 3)
    assertBool "avlAsc lookup 4" (AVL.lookupAVLMap compareNat 4 avlAsc == Just False)
    assertBool "avlAsc toAscList" (AVL.toAscListAVLMap avlAsc == ((1, True) : (2, False) : (3, True) : (4, False) : (5, True) : (6, False) : (7, True) : []))
    let avlDesc =
            AVL.fromListAVLMap
                compareNat
                natIsTotalOrder
                ((7, True) : (6, False) : (5, True) : (4, False) : (3, True) : (2, False) : (1, True) : [])
    assertBool "avlDesc size" (AVL.sizeAVLMap avlDesc == 7)
    assertBool "avlDesc height <= 3" (AVL.heightAVLMap avlDesc == 3)
    assertBool "avlDesc toAscList" (AVL.toAscListAVLMap avlDesc == AVL.toAscListAVLMap avlAsc)
    let avlZig =
            AVL.fromListAVLMap
                compareNat
                natIsTotalOrder
                ((10, False) : (2, True) : (8, False) : (4, True) : (6, False) : (5, True) : (10, True) : [])
    assertBool "avlZig size" (AVL.sizeAVLMap avlZig == 6)
    assertBool "avlZig height <= 4" (AVL.heightAVLMap avlZig == 3)
    assertBool "avlZig lookup 10 updated" (AVL.lookupAVLMap compareNat 10 avlZig == Just True)
    assertBool "avlZig lookup 5" (AVL.lookupAVLMap compareNat 5 avlZig == Just True)
    assertBool "avlZig lookup 9 absent" (AVL.lookupAVLMap compareNat 9 avlZig == Nothing)
    assertBool "avlZig toAscList" (AVL.toAscListAVLMap avlZig == ((2, True) : (4, True) : (5, True) : (6, False) : (8, False) : (10, True) : []))

    -- Exercise binary radix trie NatMap + specification laws
    let nm0 = NM.fromListNat ((0, True) : (5, False) : (12, True) : (5, True) : [])
    assertBool "natMap size" (NM.sizeNatMap nm0 == 3)
    assertBool "natMap lookup 0" (NM.lookupNat 0 nm0 == Just True)
    assertBool "natMap lookup 5 updated" (NM.lookupNat 5 nm0 == Just True)
    assertBool "natMap lookup 12" (NM.lookupNat 12 nm0 == Just True)
    assertBool "natMap lookup 7 absent" (NM.lookupNat 7 nm0 == Nothing)
    let nm1 = NM.deleteNat 5 nm0
    assertBool "natMap delete 5 size" (NM.sizeNatMap nm1 == 2)
    assertBool "natMap delete 5 absent" (NM.lookupNat 5 nm1 == Nothing)
    assertBool "natMap delete preserves 12" (NM.lookupNat 12 nm1 == Just True)
    let nmAdj = NM.adjustNat not 12 nm1
    assertBool "natMap adjust 12" (NM.lookupNat 12 nmAdj == Just False)
    assertBool "natMap adjust preserves 0" (NM.lookupNat 0 nmAdj == Just True)
    let nmA = NM.fromListNat ((0, 1 :: Nat) : (5, 2) : (12, 3) : [])
        nmB = NM.fromListNat ((5, 10 :: Nat) : (7, 4) : [])
        nmU = NM.unionWithNat plus nmA nmB
    assertBool "natMap unionWith 0" (NM.lookupNat 0 nmU == Just 1)
    assertBool "natMap unionWith 5 combined" (NM.lookupNat 5 nmU == Just 12)
    assertBool "natMap unionWith 7" (NM.lookupNat 7 nmU == Just 4)
    assertBool "natMap unionWith 12" (NM.lookupNat 12 nmU == Just 3)
    assertBool "natMap foldrWithKeyNat sum" (NM.foldrWithKeyNat (\k v acc -> plus (plus k v) acc) 0 nmU == 44)
    let emptyM :: NM.NatMap Bool
        emptyM = NM.MkNatMap Nothing NM.PEmpty
        nmOne = NM.insertBin (NM.BPos NM.POne) True emptyM
    case ( NM.binNatRoundTrip 11
         , NM.lookupBinEmpty @Bool NM.BZero
         , NM.lookupBinInsertSame (NM.BPos (NM.PX1 NM.POne)) True emptyM
         , NM.lookupBinInsertOther NM.BZero (NM.BPos NM.POne) (\case {}) True emptyM
         , NM.lookupBinDeleteSame (NM.BPos NM.POne) nmOne
         , NM.lookupBinDeleteOther (NM.BPos (NM.PX0 NM.POne)) (NM.BPos NM.POne) (\case {}) (NM.insertBin (NM.BPos (NM.PX0 NM.POne)) False emptyM)
         , NM.lookupBinAdjustSame not (NM.BPos NM.POne) nmOne
         , NM.lookupBinAdjustOther not NM.BZero (NM.BPos NM.POne) (\case {}) nmOne
         , NM.lookupBinUnionWith (\x _ -> x) (NM.BPos NM.POne) nmOne emptyM
         , NM.lookupBinMap not (NM.BPos NM.POne) nmOne
         , NM.lookupNatEmpty @Bool 3
         , NM.lookupNatInsertSame 5 True emptyM
         , NM.lookupNatInsertOther 0 1 (\case {}) True emptyM
         , NM.lookupNatDeleteSame 5 (NM.insertNat 5 True emptyM)
         , NM.lookupNatDeleteOther 0 1 (\case {}) (NM.insertNat 0 True emptyM)
         , NM.lookupNatAdjustSame not 5 (NM.insertNat 5 True emptyM)
         , NM.lookupNatAdjustOther not 0 1 (\case {}) (NM.insertNat 0 True emptyM)
         , NM.lookupNatUnionWith (\x _ -> x) 5 (NM.insertNat 5 True emptyM) emptyM
         , NM.lookupNatMap not 5 (NM.insertNat 5 True emptyM)
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()

    -- Exercise size-indexed 2-3 finger tree Seq (cons, snoc, deep splits, viewL/viewR, O(log n) indexSeq, mapSeq, toVecSeq)
    let seq10 =
            Seq.snocSeq
                ( Seq.snocSeq
                    ( Seq.snocSeq
                        ( Seq.snocSeq
                            ( Seq.snocSeq
                                ( Seq.consSeq
                                    (1 :: Nat)
                                    ( Seq.consSeq
                                        2
                                        ( Seq.consSeq
                                            3
                                            (Seq.consSeq 4 (Seq.consSeq 5 Seq.emptySeq))
                                        )
                                    )
                                )
                                6
                            )
                            7
                        )
                        8
                    )
                    9
                )
                10
    assertBool "seq length" (Seq.lengthSeq seq10 == 10)
    assertBool "seq head" (Seq.headSeq seq10 == 1)
    assertBool "seq last" (Seq.lastSeq seq10 == 10)
    assertBool "seq index 0" (Seq.indexSeq FZ seq10 == 1)
    assertBool "seq index 4" (Seq.indexSeq (FS (FS (FS (FS FZ)))) seq10 == 5)
    assertBool "seq index 9" (Seq.indexSeq (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) seq10 == 10)
    assertBool
        "seq toList"
        (Seq.toListSeq seq10 == (1 : 2 : 3 : 4 : 5 : 6 : 7 : 8 : 9 : 10 : []))
    assertBool
        "seq tail init"
        (Seq.toListSeq (Seq.initSeq (Seq.tailSeq seq10)) == (2 : 3 : 4 : 5 : 6 : 7 : 8 : 9 : []))
    assertBool
        "seq mapSeq"
        (Seq.headSeq (Seq.mapSeq (plus 10) seq10) == 11 && Seq.lastSeq (Seq.mapSeq (plus 10) seq10) == 20)
    case Seq.toVecSeq seq10 of
        _ -> pure ()
    let seqApp = Seq.appendSeq seq10 (Seq.reverseSeq seq10)
    assertBool "seq append length" (Seq.lengthSeq seqApp == 20)
    assertBool
        "seq append + reverse toList"
        ( Seq.toListSeq seqApp
            == (1 : 2 : 3 : 4 : 5 : 6 : 7 : 8 : 9 : 10 : 10 : 9 : 8 : 7 : 6 : 5 : 4 : 3 : 2 : 1 : [])
        )
    case Seq.splitAtSeqNat (4 :: Nat) seq10 of
        (seqPre, seqSuf) -> do
            assertBool "seq splitAt prefix" (Seq.toListSeq seqPre == (1 : 2 : 3 : 4 : []))
            assertBool "seq splitAt suffix" (Seq.toListSeq seqSuf == (5 : 6 : 7 : 8 : 9 : 10 : []))
            assertBool "seq append round-trip" (Seq.toListSeq (Seq.appendSeq seqPre seqSuf) == Seq.toListSeq seq10)
    assertBool "seq takeSeq" (Seq.toListSeq (Seq.takeSeq (3 :: Nat) seq10) == (1 : 2 : 3 : []))
    assertBool "seq dropSeq" (Seq.toListSeq (Seq.dropSeq (7 :: Nat) seq10) == (8 : 9 : 10 : []))

    -- Exercise Red-Black balanced map (ascending, descending, and zigzag insertions)
    let rbAsc =
            RB.fromListRBMap
                compareNat
                natIsTotalOrder
                ((1, True) : (2, False) : (3, True) : (4, False) : (5, True) : (6, False) : (7, True) : [])
    assertBool "rbAsc size" (RB.sizeRBMap rbAsc == 7)
    assertBool "rbAsc lookup 4" (RB.lookupRBMap compareNat 4 rbAsc == Just False)
    assertBool "rbAsc toAscList" (RB.toAscListRBMap rbAsc == ((1, True) : (2, False) : (3, True) : (4, False) : (5, True) : (6, False) : (7, True) : []))
    let rbDesc =
            RB.fromListRBMap
                compareNat
                natIsTotalOrder
                ((7, True) : (6, False) : (5, True) : (4, False) : (3, True) : (2, False) : (1, True) : [])
    assertBool "rbDesc size" (RB.sizeRBMap rbDesc == 7)
    assertBool "rbDesc toAscList" (RB.toAscListRBMap rbDesc == RB.toAscListRBMap rbAsc)
    let rbZig =
            RB.fromListRBMap
                compareNat
                natIsTotalOrder
                ((10, False) : (2, True) : (8, False) : (4, True) : (6, False) : (5, True) : (10, True) : [])
    assertBool "rbZig size" (RB.sizeRBMap rbZig == 6)
    assertBool "rbZig lookup 10 updated" (RB.lookupRBMap compareNat 10 rbZig == Just True)
    assertBool "rbZig lookup 5" (RB.lookupRBMap compareNat 5 rbZig == Just True)
    assertBool "rbZig lookup 9 absent" (RB.lookupRBMap compareNat 9 rbZig == Nothing)
    assertBool "rbZig member 6" (RB.memberRBMap compareNat 6 rbZig)
    assertBool "rbZig toAscList" (RB.toAscListRBMap rbZig == ((2, True) : (4, True) : (5, True) : (6, False) : (8, False) : (10, True) : []))
    let rbMapped = RB.mapRBMap not rbZig
    assertBool "rbMapped lookup 5" (RB.lookupRBMap compareNat 5 rbMapped == Just False)
    assertBool "rbMapped blackHeight preserved" (RB.blackHeightRBMap rbMapped == RB.blackHeightRBMap rbZig)

    -- Exercise binary radix set NatSet + full propositional set-algebra proofs
    let ns1 = NS.fromListNatSet (0 : 3 : 6 : 10 : [])
        ns2 = NS.fromListNatSet (3 : 6 : 9 : [])
        nsUnion = NS.unionNatSet ns1 ns2
        nsInter = NS.interNatSet ns1 ns2
        nsDiff = NS.diffNatSet ns1 ns2
    assertBool "natSet size ns1" (NS.sizeNatSet ns1 == 4)
    assertBool "natSet union size" (NS.sizeNatSet nsUnion == 5)
    assertBool "natSet inter size" (NS.sizeNatSet nsInter == 2)
    assertBool "natSet diff size" (NS.sizeNatSet nsDiff == 2)
    assertBool "natSet union member 9" (NS.memberNatSet 9 nsUnion)
    assertBool "natSet inter member 6" (NS.memberNatSet 6 nsInter)
    assertBool "natSet inter not member 10" (not (NS.memberNatSet 10 nsInter))
    assertBool "natSet diff member 0" (NS.memberNatSet 0 nsDiff)
    assertBool "natSet diff not member 3" (not (NS.memberNatSet 3 nsDiff))
    let emptyS = NS.MkNatSet False NS.PSEmpty
        sA = NS.insertBinSet (NM.BPos (NM.PX1 NM.POne)) (NS.insertBinSet NM.BZero emptyS)
        sB = NS.insertBinSet (NM.BPos (NM.PX0 NM.POne)) (NS.insertBinSet NM.BZero emptyS)
    case ( NS.memberBinEmpty NM.BZero
         , NS.memberBinInsertSame (NM.BPos (NM.PX1 NM.POne)) emptyS
         , NS.memberBinInsertOther NM.BZero (NM.BPos NM.POne) (\case {}) emptyS
         , NS.memberBinDeleteSame (NM.BPos (NM.PX1 NM.POne)) sA
         , NS.memberBinDeleteOther NM.BZero (NM.BPos (NM.PX1 NM.POne)) (\case {}) sA
         , NS.memberBinUnion (NM.BPos (NM.PX0 NM.POne)) sA sB
         , NS.memberBinInter NM.BZero sA sB
         , NS.memberBinDiff (NM.BPos (NM.PX1 NM.POne)) sA sB
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()

    -- Exercise big-endian Patricia trie IntMap and IntSet (including negative & boundary Int keys)
    let im1 :: IM.IntMap Int
        im1 =
            IM.fromList
                ( (10, 100)
                    : (negate 5, 50)
                    : (0, 1)
                    : (minBound, 7)
                    : (maxBound, 9)
                    : (3, 30)
                    : (10, 101)
                    : []
                )
        im2 :: IM.IntMap Int
        im2 = IM.fromList ((negate 5, 5) : (3, 3) : (42, 420) : (0, 2) : [])
    assertBool "intMap invariant im1" (IM.checkInvariant im1)
    assertBool "intMap invariant im2" (IM.checkInvariant im2)
    assertBool "intMap size" (IM.size im1 == 6)
    assertBool "intMap lookup 10 updated" (IM.lookup 10 im1 == Just 101)
    assertBool "intMap lookup -5" (IM.lookup (negate 5) im1 == Just 50)
    assertBool "intMap lookup minBound" (IM.lookup minBound im1 == Just 7)
    assertBool "intMap lookup maxBound" (IM.lookup maxBound im1 == Just 9)
    assertBool "intMap lookup absent" (IM.lookup 99 im1 == Nothing)
    assertBool
        "intMap toAscList signed order"
        ( IM.toAscList im1
            == ( (minBound, 7)
                    : (negate 5, 50)
                    : (0, 1)
                    : (3, 30)
                    : (10, 101)
                    : (maxBound, 9)
                    : []
               )
        )
    let imDel = IM.delete (negate 5) (IM.delete 10 im1)
    assertBool "intMap delete invariant" (IM.checkInvariant imDel)
    assertBool "intMap delete size" (IM.size imDel == 4)
    assertBool "intMap delete lookup -5" (IM.lookup (negate 5) imDel == Nothing)
    assertBool "intMap delete preserves minBound" (IM.lookup minBound imDel == Just 7)
    let imUnion = IM.unionWith (+) im1 im2
        imInter = IM.intersectionWith (+) im1 im2
        imDiff = IM.difference im1 im2
    assertBool "intMap union invariant" (IM.checkInvariant imUnion)
    assertBool "intMap inter invariant" (IM.checkInvariant imInter)
    assertBool "intMap diff invariant" (IM.checkInvariant imDiff)
    assertBool "intMap union lookup 3" (IM.lookup 3 imUnion == Just 33)
    assertBool "intMap union lookup 42" (IM.lookup 42 imUnion == Just 420)
    assertBool "intMap inter toAscList" (IM.toAscList imInter == ((negate 5, 55) : (0, 3) : (3, 33) : []))
    assertBool "intMap diff toAscList" (IM.toAscList imDiff == ((minBound, 7) : (10, 101) : (maxBound, 9) : []))

    let is1 = IS.fromList (5 : negate 2 : 0 : 100 : negate 2 : [])
        is2 = IS.fromList (0 : 100 : 7 : [])
    assertBool "intSet invariant" (IS.checkInvariant is1 && IS.checkInvariant (IS.union is1 is2))
    assertBool "intSet size" (IS.size is1 == 4)
    assertBool "intSet toAscList" (IS.toAscList is1 == (negate 2 : 0 : 5 : 100 : []))
    assertBool "intSet union" (IS.toAscList (IS.union is1 is2) == (negate 2 : 0 : 5 : 7 : 100 : []))
    assertBool "intSet inter" (IS.toAscList (IS.intersection is1 is2) == (0 : 100 : []))
    assertBool "intSet diff" (IS.toAscList (IS.difference is1 is2) == (negate 2 : 5 : []))

    -- Exercise intrinsically verified Leftist MinHeap (zero-bit proofs, O(1) findMin, O(log n) merge/deleteMin, verified heapSort)
    let h1 = Heap.fromListHeap compareNat natIsTotalOrder ((7 :: Nat) : 2 : 9 : 2 : 5 : 1 : 8 : 3 : [])
        h2 = Heap.fromListHeap compareNat natIsTotalOrder ((6 :: Nat) : 0 : 4 : [])
        hAll = Heap.mergeHeap compareNat natIsTotalOrder h1 h2
    assertBool "heap not null" (not (Heap.nullHeap hAll))
    assertBool "heap size" (Heap.sizeHeap hAll == 11)
    assertBool "heap findMin" (Heap.findMin hAll == Just 0)
    assertBool
        "heap toAscList"
        (Heap.toAscListHeap compareNat natIsTotalOrder hAll == (0 : 1 : 2 : 2 : 3 : 4 : 5 : 6 : 7 : 8 : 9 : []))
    case Heap.deleteMin compareNat natIsTotalOrder hAll of
        Just (minElem, hRest) -> do
            assertBool "heap deleteMin value" (minElem == 0)
            assertBool "heap deleteMin next min" (Heap.findMin hRest == Just 1)
            assertBool "heap deleteMin size" (Heap.sizeHeap hRest == 10)
        Nothing -> error "expected non-empty heap"
    case Heap.heapSort compareNat natIsTotalOrder ((5 :: Nat) : 1 : 4 : 1 : 3 : 2 : 0 : []) of
        Pair sortedXs _ ->
            assertBool "heapSort sorted result" (sortedXs == (0 : 1 : 1 : 2 : 3 : 4 : 5 : []))

    -- Exercise vertex-count-indexed Graph, verified Path witnesses, constructive BFS, and Kahn topological sort
    let v0, v1, v2, v3, v4 :: Fin (5 :: Nat)
        v0 = FZ
        v1 = FS FZ
        v2 = FS (FS FZ)
        v3 = FS (FS (FS FZ))
        v4 = FS (FS (FS (FS FZ)))
        dag5 :: Graph.Graph (5 :: Nat)
        dag5 =
            Graph.fromEdgesGraph
                (5 :: Nat)
                ((v0, v1) : (v0, v2) : (v1, v3) : (v2, v3) : (v3, v4) : (v0, v3) : [])
    assertBool "graph outDegree v0" (Graph.outDegreeGraph v0 dag5 == 3)
    assertBool "graph inDegree v3" (lookupVec v3 (Graph.inDegreesGraph (5 :: Nat) dag5) == 3)
    assertBool "graph inDegree v0" (lookupVec v0 (Graph.inDegreesGraph (5 :: Nat) dag5) == 0)
    -- Constructive BFS finds shortest verified Path from v0 to v4 (length 2 via shortcut v0 -> v3 -> v4)
    case Graph.findPathGraph (5 :: Nat) dag5 v0 v4 of
        Just p04 -> do
            assertBool "graph shortest path length" (Graph.pathLength p04 == 2)
            assertBool "graph shortest path vertices" (Graph.pathVertices v0 p04 == (v0 : v3 : v4 : []))
            let pSelf :: Graph.Path dag5 v4 v4
                pSelf = Graph.PathNil
                pApp = Graph.pathAppend p04 pSelf
            assertBool "graph pathAppend length" (Graph.pathLength pApp == 2)
        Nothing -> error "expected verified path v0 -> v4"
    case Graph.findPathGraph (5 :: Nat) dag5 v4 v0 of
        Nothing -> pure ()
        Just _ -> error "expected no path v4 -> v0 in DAG"
    -- Reversing the DAG makes v0 reachable from v4 with a verified path of length 2
    let revDag5 :: Graph.Graph (5 :: Nat)
        revDag5 = Graph.reverseGraph (5 :: Nat) dag5
    case Graph.findPathGraph (5 :: Nat) revDag5 v4 v0 of
        Just p40 -> assertBool "graph reversed path length" (Graph.pathLength p40 == 2)
        Nothing -> error "expected verified path v4 -> v0 in reversed DAG"
    let reach1 = Graph.reachableGraph (5 :: Nat) dag5 v1
    assertBool "graph reach1 v1" (lookupVec v1 reach1)
    assertBool "graph reach1 v3" (lookupVec v3 reach1)
    assertBool "graph reach1 v4" (lookupVec v4 reach1)
    assertBool "graph reach1 not v2" (not (lookupVec v2 reach1))
    assertBool "graph dag5 acyclic" (not (Graph.hasCycleGraph (5 :: Nat) dag5))
    case Graph.topSortGraph (5 :: Nat) dag5 of
        Just order -> assertBool "graph dag5 valid topSort" (Graph.isValidTopOrder (5 :: Nat) dag5 order)
        Nothing -> error "expected valid topological sort for DAG"
    case Graph.topSortGraphCertified (5 :: Nat) dag5 of
        Just topOrd -> do
            assertBool "graph dag5 certified topSort valid" (Graph.isValidTopOrder (5 :: Nat) dag5 (Graph.topOrderList topOrd))
            case Graph.findPathGraph (5 :: Nat) dag5 v0 v1 of
                Just (Graph.PathCons _ e01 Graph.PathNil) ->
                    case Graph.findPathGraph (5 :: Nat) dag5 v1 v0 of
                        Nothing -> pure ()
                        Just back -> case Graph.topOrderNoCycle (5 :: Nat) topOrd v0 v1 e01 back of {}
                _ -> error "expected direct edge v0 -> v1"
        Nothing -> error "expected certified TopOrder for DAG"
    let cyc5 :: Graph.Graph (5 :: Nat)
        cyc5 = Graph.addEdgeGraph v4 v1 dag5
    assertBool "graph cyc5 hasCycle" (Graph.hasCycleGraph (5 :: Nat) cyc5)
    case Graph.topSortGraph (5 :: Nat) cyc5 of
        Nothing -> pure ()
        Just _ -> error "expected topSortGraph Nothing on cyclic graph"
    case Graph.topSortGraphCertified (5 :: Nat) cyc5 of
        Nothing -> pure ()
        Just _ -> error "expected topSortGraphCertified Nothing on cyclic graph"

    -- Kosaraju SCCs + verified condensation DAG
    let sccInput :: Graph.Graph (5 :: Nat)
        sccInput =
            Graph.fromEdgesGraph
                (5 :: Nat)
                ((v0, v1) : (v1, v0) : (v1, v2) : (v2, v3) : (v3, v2) : (v3, v4) : [])
        sccs = Graph.sccGraph (5 :: Nat) sccInput
    assertBool "graph scc count" (size sccs == 3)
    assertBool
        "graph scc component sizes"
        ( case sccs of
            (c1 : c2 : c3 : []) -> size c1 == 2 && size c2 == 2 && size c3 == 1
            _ -> False
        )
    case Graph.sccCondensationGraph (5 :: Nat) sccInput of
        Just (Graph.MkSccCondensation k comps compOf condG condOrd) -> do
            assertBool "scc condensation count == 3" (k == 3)
            assertBool "scc condensation topOrder valid" (Graph.isValidTopOrder k condG (Graph.topOrderList condOrd))
            assertBool "scc condensation v0 and v1 same comp" (lookupVec v0 compOf == lookupVec v1 compOf)
            assertBool "scc condensation v2 and v3 same comp" (lookupVec v2 compOf == lookupVec v3 compOf)
            assertBool "scc condensation v0 and v4 distinct comp" (not (lookupVec v0 compOf == lookupVec v4 compOf))
            assertBool
                "scc condensation non-empty first comp"
                (case comps of VCons c0 _ -> not (size c0 == 0); VNil -> False)
        Nothing -> error "expected verified SccCondensation"

    -- Edge-labeled LabeledGraph + proof-producing BFS findLabeledPath & foldLabeledPath
    let lg5 :: Graph.LabeledGraph (5 :: Nat) Int
        lg5 =
            Graph.addSymLabeledEdge
                v2
                v4
                24
                42
                ( Graph.fromLabeledEdges
                    (5 :: Nat)
                    ((v0, v1, 10) : (v1, v2, 20) : (v2, v3, 30) : (v3, v4, 40) : [])
                )
    case Graph.findLabeledPath (5 :: Nat) lg5 v0 v4 of
        Just lp -> do
            assertBool "labeled BFS shortest length == 3" (Graph.lPathLength lp == 3)
            assertBool "labeled BFS vertices" (Graph.lPathVertices v0 lp == (v0 : v1 : v2 : v4 : []))
            assertBool "labeled BFS labels" (Graph.lPathLabels lp == (10 : 20 : 24 : []))
            let folded :: Graph.LabeledPath lg5 v0 v4
                folded = Graph.foldLabeledPath Graph.LPathNil Graph.lPathAppend (\_ mid lbl e -> Graph.lPathEdge mid lbl e) v0 lp
            assertBool "foldLabeledPath length" (Graph.lPathLength folded == 3)
        Nothing -> error "expected verified LabeledPath v0 -> v4"
    case Graph.findLabeledPath (5 :: Nat) lg5 v4 v0 of
        Nothing -> pure ()
        Just _ -> error "expected no LabeledPath v4 -> v0"

    -- WeightedGraph + constructive Dijkstra shortest verified WeightedPath
    let wg5 :: Graph.WeightedGraph (5 :: Nat)
        wg5 =
            Graph.fromWeightedEdges
                (5 :: Nat)
                ((v0, v3, 10) : (v0, v1, 2) : (v1, v2, 3) : (v2, v3, 1) : (v1, v3, 7) : (v3, v4, 2) : [])
    case Graph.dijkstraGraph (5 :: Nat) wg5 v0 v4 of
        Just wp -> do
            assertBool "dijkstra shortest path cost" (Graph.wPathCost wp == 8)
            assertBool "dijkstra shortest path vertices" (Graph.wPathVertices v0 wp == (v0 : v1 : v2 : v3 : v4 : []))
        Nothing -> error "expected verified Dijkstra path v0 -> v4"
    case Graph.dijkstraGraph (5 :: Nat) wg5 v4 v0 of
        Nothing -> pure ()
        Just _ -> error "expected no Dijkstra path v4 -> v0"

    -- Exercise comparator-driven prefix Trie + verified lookup/insert/delete/map laws
    let tr0 :: Trie.Trie Nat Bool
        tr0 =
            Trie.fromListTrie
                compareNat
                ( ((1 : 2 : []), True)
                    : ((1 : 3 : []), False)
                    : ((1 : []), True)
                    : ((2 : 0 : []), False)
                    : []
                )
    assertBool "trie size" (Trie.sizeTrie tr0 == 4)
    assertBool "trie lookup [1,2]" (Trie.lookupTrie compareNat (1 : 2 : []) tr0 == Just True)
    assertBool "trie lookup [1,3]" (Trie.lookupTrie compareNat (1 : 3 : []) tr0 == Just False)
    assertBool "trie lookup absent" (Trie.lookupTrie compareNat (1 : 4 : []) tr0 == Nothing)
    let trDup :: Trie.Trie Nat String
        trDup =
            Trie.fromListTrie
                compareNat
                ((((0 :: Nat) : []), "first") : (((0 :: Nat) : []), "last") : [])
    assertBool "trie duplicate later wins" (Trie.lookupTrie compareNat ((0 :: Nat) : []) trDup == Just "last")
    assertBool
        "trie keysWithPrefix [1]"
        ( Trie.keysWithPrefixTrie compareNat (1 : []) tr0
            == ( ((1 : []), True)
                    : ((1 : 2 : []), True)
                    : ((1 : 3 : []), False)
                    : []
               )
        )
    let trDel = Trie.pruneTrie (Trie.deleteTrie compareNat (2 : 0 : []) tr0)
    assertBool "trie delete + prune size" (Trie.sizeTrie trDel == 3)
    assertBool "trie delete absent" (Trie.lookupTrie compareNat (2 : 0 : []) trDel == Nothing)
    assertBool "trie prune empty -> null" (Trie.nullTrie (Trie.pruneTrie (Trie.deleteTrie compareNat (1 : []) (Trie.insertTrie compareNat (1 : []) True Trie.emptyTrie))))
    case ( Trie.lookupTrieEmpty compareNat ((1 :: Nat) : 2 : [])
         , Trie.lookupTrieInsertSame compareNat natIsTotalOrder ((1 :: Nat) : 2 : []) True tr0
         , Trie.lookupTrieDeleteSame compareNat natIsTotalOrder ((1 :: Nat) : 2 : []) tr0
         , Trie.lookupTrieMap compareNat not ((1 :: Nat) : 2 : []) tr0
         ) of
        (Refl, Refl, Refl, Refl) -> pure ()

    -- Verify runtime spine strictness (!) on retained-constructor tree and heap nodes
    assertThrowsStrict
        "BST.Node left subtree"
        (BST.Node (1 :: Nat) True (error "strict-bst-left") BST.Leaf :: BST.BST compareNat NegInf PosInf Bool)
    assertThrowsStrict
        "BST.Node right subtree"
        (BST.Node (1 :: Nat) True BST.Leaf (error "strict-bst-right") :: BST.BST compareNat NegInf PosInf Bool)
    assertThrowsStrict
        "AVL.ANode balance witness"
        (AVL.ANode (1 :: Nat) (error "strict-avl-bal") True AVL.ALeaf AVL.ALeaf :: AVL.AVL compareNat NegInf PosInf (1 :: Nat) Bool)
    assertThrowsStrict
        "AVL.ANode left subtree"
        (AVL.ANode (1 :: Nat) AVL.BalE True (error "strict-avl-left") AVL.ALeaf :: AVL.AVL compareNat NegInf PosInf (1 :: Nat) Bool)
    assertThrowsStrict
        "RB.RNode left subtree"
        (RB.RNode (1 :: Nat) True (error "strict-rb-r-left") RB.RBLeaf :: RB.RB compareNat NegInf PosInf RB.R Zero Bool)
    assertThrowsStrict
        "RB.BNode right subtree"
        (RB.BNode (1 :: Nat) True RB.RBLeaf (error "strict-rb-b-right") :: RB.RB compareNat NegInf PosInf RB.B (1 :: Nat) Bool)
    assertThrowsStrict
        "Heap.HNode left child"
        (Heap.HNode (1 :: Nat) (Seq.SSucc Seq.SZero) (error "strict-heap-left") Heap.HEmpty :: Heap.LeftistHeap compareNat NegInf (1 :: Nat))

    -- Exercise length-indexed banker's Queue (FIFO order across rotations, mapQ, appendQ, fromListQ, strictness)
    let q0 :: Q.Queue Zero Int
        q0 = Q.emptyQ
        q1 = Q.snocQ q0 10
        q2 = Q.snocQ q1 20
        q3 = Q.snocQ q2 30
        q4 = Q.snocQ q3 40
        q5 = Q.snocQ q4 50
    assertBool "queue empty nullQ" (Q.nullQ q0 && Q.sizeQ q0 == 0)
    assertBool "queue snocQ sizeQ == 5" (not (Q.nullQ q5) && Q.sizeQ q5 == 5 && Q.lengthQ q5 == (5 :: Nat))
    assertBool "queue headQ == 10" (Q.headQ q5 == 10)
    assertBool "queue toListQ FIFO" (Q.toListQ q5 == (10 : 20 : 30 : 40 : 50 : []))
    case Q.unconsQ q5 of
        (qh1, q4') -> do
            assertBool "queue unconsQ 1" (qh1 == 10 && Q.headQ q4' == 20 && Q.toListQ q4' == (20 : 30 : 40 : 50 : []))
            let q5' = Q.snocQ q4' 60
            assertBool "queue interleaved snoc/uncons" (Q.toListQ q5' == (20 : 30 : 40 : 50 : 60 : []))
            assertBool "queue tailQ" (Q.toListQ (Q.tailQ q5') == (30 : 40 : 50 : 60 : []))
    assertBool "queue mapQ" (Q.toListQ (Q.mapQ (+ 1) q3) == (11 : 21 : 31 : []))
    let qCat = Q.appendQ q2 (Q.singletonQ 99)
    assertBool "queue appendQ" (Q.sizeQ qCat == 3 && Q.toListQ qCat == (10 : 20 : 99 : []))
    assertBool "queue Eq across internal splits" (qCat == Q.snocQ (Q.snocQ (Q.singletonQ 10) 20) 99)
    case Q.fromListQ ((1 :: Int) : 2 : 3 : 4 : []) of
        Pair n qFrom -> assertBool "queue fromListQ + toVecQ" (n == (4 :: Nat) && Q.toListQ qFrom == (1 : 2 : 3 : 4 : []) && Q.fromVecQ n (Q.toVecQ qFrom) == qFrom)
    assertThrowsStrict
        "Queue.MkQueue front vector"
        (Q.MkQueue (1 :: Nat) Zero LEZero (error "strict-queue-front") VNil :: Q.Queue (1 :: Nat) Int)

    -- Exercise length-indexed banker's Deque (cons/snoc/uncons/unsnoc/head/last/reverse/map/fromList/strictness)
    let dq0 :: Dq.Deque Zero Int
        dq0 = Dq.emptyD
        dq1 = Dq.snocD dq0 20
        dq2 = Dq.consD 10 dq1
        dq3 = Dq.snocD dq2 30
        dq4 = Dq.snocD dq3 40
        dq5 = Dq.snocD dq4 50
        dq6 = Dq.consD 0 dq5
    assertBool "deque empty nullD" (Dq.nullD dq0 && Dq.sizeD dq0 == 0)
    assertBool "deque sizeD == 6" (not (Dq.nullD dq6) && Dq.sizeD dq6 == 6 && Dq.lengthD dq6 == (6 :: Nat))
    assertBool "deque headD & lastD" (Dq.headD dq6 == 0 && Dq.lastD dq6 == 50)
    assertBool "deque toListD" (Dq.toListD dq6 == (0 : 10 : 20 : 30 : 40 : 50 : []))
    assertBool "deque reverseD" (Dq.toListD (Dq.reverseD dq6) == (50 : 40 : 30 : 20 : 10 : 0 : []))
    assertBool "deque mapD" (Dq.toListD (Dq.mapD (+ 1) dq4) == (11 : 21 : 31 : 41 : []))
    -- Drain from front across halving rebalance, then drain from back across halving rebalance
    case Dq.unconsD dq6 of
        (a0, dqA) -> case Dq.unconsD dqA of
            (a1, dqB) -> case Dq.unconsD dqB of
                (a2, dqC) -> case Dq.unsnocD dqC of
                    (dqD, z5) -> case Dq.unsnocD dqD of
                        (dqE, z4) -> case Dq.unsnocD dqE of
                            (dqF, z3) ->
                                assertBool
                                    "deque front+back drain with rebalancing"
                                    (a0 == 0 && a1 == 10 && a2 == 20 && z5 == 50 && z4 == 40 && z3 == 30 && Dq.nullD dqF)
    case Dq.fromListD ((1 :: Int) : 2 : 3 : 4 : 5 : []) of
        Pair n dqFrom ->
            assertBool
                "deque fromListD/toVecD/fromVecD/Eq"
                (n == (5 :: Nat) && Dq.toListD dqFrom == (1 : 2 : 3 : 4 : 5 : []) && Dq.fromVecD n (Dq.toVecD dqFrom) == dqFrom)
    assertThrowsStrict
        "Deque.DDeep front vector"
        (Dq.DDeep Zero Zero (error "strict-deque-front") (VCons (1 :: Int) VNil) :: Dq.Deque (2 :: Nat) Int)
    assertThrowsStrict
        "Deque.DDeep rear vector"
        (Dq.DDeep Zero Zero (VCons (1 :: Int) VNil) (error "strict-deque-rear") :: Dq.Deque (2 :: Nat) Int)

    streamLaws
    putStrLn "dependent-containers-laws: ok"
