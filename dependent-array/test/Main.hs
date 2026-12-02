{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE ListTuplePuns #-}

module Main (main) where

import Data.Array.Dependent (
    Array,
    appendArray,
    dropArray,
    foldlArray,
    fromVec,
    fromVecArray,
    fromVecArrayCertified,
    indexArray,
    indexArrayAt,
    indexArrayIx,
    indexArraySpec,
    indexFromVec,
    indexMapArray,
    indexUpdateArrayOther,
    indexUpdateArraySame,
    indexZipWithArray,
    ixToInt,
    lengthArray,
    mapArray,
    mkIx,
    replicateArray,
    replicateArrayCertified,
    reverseArray,
    sliceArray,
    splitAtArray,
    tabulateArray,
    tabulateArrayCertified,
    tabulateIxArray,
    takeArray,
    toListArray,
    toVecArray,
    updateArray,
    zipWithArray,
 )
import Data.Array.Int.Dependent qualified as IA
import Data.Array.Linear.Dependent qualified as LA
import Data.Array.Mutable.Linear.Dependent qualified as MA
import Data.BitSet.Dependent qualified as BS
import Data.Buffer.Linear.Dependent qualified as Buf
import Data.ByteSlice.Dependent qualified as Bytes
import Data.DisjointSet.Dependent qualified as DS
import Data.Fin.Dependent (Fin (..), finToNat (..))
import Data.Linear.Dependent (Ur (..))
import Data.Matrix.Dependent qualified as M
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), plus (..))
import Data.RingBuffer.Dependent qualified as RB
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Text.UTF8.Dependent qualified as Utf8
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import Data.Word (Word8)
import Prelude

assertBool :: String -> Bool -> IO ()
assertBool _ True = pure ()
assertBool label False = error ("Assertion failed: " <> label)

type N4 = Succ (Succ (Succ (Succ Zero)))

-- | Build an array by linear in-place mutation + swap + zero-copy freeze.
buildByLinearSwap :: Array N4 Int
buildByLinearSwap =
    MA.allocArray
        (Succ (Succ (Succ (Succ Zero))))
        0
        ( \m0 ->
            let m1 = MA.write FZ 10 m0
                m2 = MA.write (FS FZ) 20 m1
                m3 = MA.write (FS (FS FZ)) 30 m2
                m4 = MA.write (FS (FS (FS FZ))) 40 m3
             in case MA.read (FS FZ) m4 of
                    (Ur v1, m5) ->
                        let m6 = MA.write (FS FZ) (v1 + 5) m5
                            m7 = MA.swap FZ (FS (FS (FS FZ))) m6
                         in MA.freeze m7
        )

-- | Build an unboxed IntArray by linear in-place mutation + swap + zero-copy freeze.
buildIntByLinearSwap :: IA.IntArray N4
buildIntByLinearSwap =
    IA.allocIntArray
        (Succ (Succ (Succ (Succ Zero))))
        0
        ( \m0 ->
            let m1 = IA.writeMIntArray FZ 10 m0
                m2 = IA.writeMIntArray (FS FZ) 20 m1
                m3 = IA.writeMIntArray (FS (FS FZ)) 30 m2
                m4 = IA.writeMIntArray (FS (FS (FS FZ))) 40 m3
             in case IA.readMIntArray (FS FZ) m4 of
                    (Ur v1, m5) ->
                        let m6 = IA.writeMIntArray (FS FZ) (v1 + 5) m5
                            m7 = IA.swapMIntArray FZ (FS (FS (FS FZ))) m6
                         in IA.freezeIntArray m7
        )

-- | Thaw an IntArray, swap two verified Ix slots in place, and zero-copy freeze.
swapIntInPlaceAndFreeze :: forall {n :: Nat}. IA.Ix n -> IA.Ix n -> IA.IntArray n -> IA.IntArray n
swapIntInPlaceAndFreeze i j arr =
    IA.thawIntArray arr (\marr -> IA.freezeIntArray (IA.swapMIntArrayIx i j marr))
{-# NOINLINE swapIntInPlaceAndFreeze #-}

-- | Concatenate two IntArrays via bulk copyByteArray# + zero-copy freeze.
appendIntBench :: forall {m :: Nat} {n :: Nat}. IA.IntArray m -> IA.IntArray n -> IA.IntArray (plus m n)
appendIntBench = IA.appendIntArray
{-# NOINLINE appendIntBench #-}

-- | Extract a verified slice of an IntArray via bulk copyByteArray# + zero-copy freeze.
sliceIntBench ::
    forall {n :: Nat}.
    foreach (off :: Nat) ->
    foreach (len :: Nat) ->
    LE (plus off len) n ->
    IA.IntArray n ->
    IA.IntArray len
sliceIntBench = IA.sliceIntArray
{-# NOINLINE sliceIntBench #-}

main :: IO ()
main = do
    -- Linear mutable allocation, in-place write/read/swap, and zero-copy freeze
    let a0 = buildByLinearSwap
    assertBool "linear length" (lengthArray a0 == 4)
    assertBool "linear list" (toListArray a0 == [40, 25, 30, 10])
    assertBool "indexArray FZ" (indexArray FZ a0 == 40)
    assertBool "indexArray 1" (indexArray (FS FZ) a0 == 25)
    assertBool "indexArrayAt 2" (indexArrayAt (Succ (Succ Zero)) (LESucc (LESucc (LESucc LEZero))) a0 == 30)
    assertBool "indexArray 3" (indexArray (FS (FS (FS FZ))) a0 == 10)

    -- Boundary-checked Ix creation and unchecked O(1) indexing
    case mkIx 2 a0 of
        Just ix -> assertBool "mkIx 2" (indexArrayIx ix a0 == 30 && ixToInt ix == 2)
        Nothing -> error "expected valid Ix 2"
    case mkIx 4 a0 of
        Nothing -> pure ()
        Just _ -> error "expected Nothing for out-of-bounds 4"
    case mkIx (-1) a0 of
        Nothing -> pure ()
        Just _ -> error "expected Nothing for negative index"

    -- replicateArray, tabulateArray, tabulateIxArray
    let rep :: Array N4 Int
        rep = replicateArray (Succ (Succ (Succ (Succ Zero)))) 7
    assertBool "replicateArray" (toListArray rep == [7, 7, 7, 7])
    let tab :: Array N4 Int
        tab = tabulateIxArray (Succ (Succ (Succ (Succ Zero)))) (\ix -> ixToInt ix * 3)
    assertBool "tabulateIxArray" (toListArray tab == [0, 3, 6, 9])
    let tabF :: Array N4 Int
        tabF =
            tabulateArray
                (Succ (Succ (Succ (Succ Zero))))
                ( \case
                    FZ -> 100
                    FS FZ -> 200
                    FS (FS FZ) -> 300
                    FS (FS (FS FZ)) -> 400
                    FS (FS (FS (FS z))) -> case z of {}
                )
    assertBool "tabulateArray" (toListArray tabF == [100, 200, 300, 400])

    -- Length-preserving mapArray, zipWithArray, reverseArray, updateArray, foldlArray
    let mapped = mapArray (* 2) tab
    assertBool "mapArray" (toListArray mapped == [0, 6, 12, 18])
    let zipped = zipWithArray (+) a0 mapped
    assertBool "zipWithArray" (toListArray zipped == [40, 31, 42, 28])
    assertBool "reverseArray" (toListArray (reverseArray a0) == [10, 30, 25, 40])
    assertBool "updateArray" (toListArray (updateArray (FS FZ) 99 a0) == [40, 99, 30, 10])
    assertBool "original unchanged after updateArray" (toListArray a0 == [40, 25, 30, 10])
    assertBool "foldlArray sum" (foldlArray (+) 0 a0 == 105)

    -- Vec <-> Array round-trip and audited equational specification laws
    let v0 :: Vec Int N4
        v0 = VCons 1 (VCons 2 (VCons 3 (VCons 4 VNil)))
    let av :: Array N4 Int
        av = fromVecArray (Succ (Succ (Succ (Succ Zero)))) v0
    assertBool "fromVecArray" (toListArray av == [1, 2, 3, 4])
    assertBool "fromVec" (toListArray (fromVec v0) == [1, 2, 3, 4])
    assertBool "toVecArray" (toVecArray (Succ (Succ (Succ (Succ Zero)))) av == v0)
    let vNat :: Vec Nat N4
        vNat = VCons Zero (VCons (Succ Zero) (VCons (Succ (Succ Zero)) (VCons (Succ (Succ (Succ Zero))) VNil)))
        aNat :: Array N4 Nat
        aNat = fromVec vNat
    case ( indexFromVec (FS FZ) v0
         , indexMapArray (\x -> Succ x) (FS FZ) aNat
         , indexZipWithArray (\x y -> plus x y) (FS FZ) aNat aNat
         , indexUpdateArraySame (FS FZ) (99 :: Int) av
         , indexUpdateArrayOther (FS FZ) (FS (FS FZ)) (\case {}) (99 :: Int) av
         ) of
        (Refl, Refl, Refl, Refl, Refl) -> pure ()
    let arrIdx1 :: Fin N4
        arrIdx1 = FS FZ
    case fromVecArrayCertified (Succ (Succ (Succ (Succ Zero)))) v0 of
        Pair arrF specF -> case indexArraySpec specF arrIdx1 of
            Refl -> assertBool "fromVecArrayCertified" (indexArray arrIdx1 arrF == 2)
    case replicateArrayCertified (Succ (Succ (Succ (Succ Zero)))) (7 :: Int) of
        Pair arrR specR -> case indexArraySpec specR arrIdx1 of
            Refl -> assertBool "replicateArrayCertified" (indexArray arrIdx1 arrR == 7)
    case tabulateArrayCertified (Succ (Succ (Succ (Succ Zero)))) finToNat (\i -> Reveal (finToNat i) Refl) of
        Pair arrT specT -> case indexArraySpec specT arrIdx1 of
            Refl -> assertBool "tabulateArrayCertified" (indexArray arrIdx1 arrT == Succ Zero)

    -- Linear thaw + modifyIx + size + freeze
    let a1 =
            MA.thaw
                a0
                ( \m0 ->
                    case MA.size m0 of
                        (Ur sz, m1) ->
                            let m2 = MA.modifyIx (MA.finToIx (FS (FS FZ))) (+ sz) m1
                             in MA.freeze m2
                )
    assertBool "thaw + size + modifyIx + freeze" (toListArray a1 == [40, 25, 34, 10])

    -- Unboxed ByteArray#-backed IntArray + linear MIntArray + zero-copy unsafeFreezeByteArray#
    let ia0 = buildIntByLinearSwap
    assertBool "intArray length" (IA.lengthIntArray ia0 == 4)
    assertBool "intArray list" (IA.toListIntArray ia0 == [40, 25, 30, 10])
    assertBool "intArray sum" (IA.sumIntArray ia0 == 105)
    assertBool "intArray foldl" (IA.foldlIntArray (+) 0 ia0 == 105)
    assertBool "indexIntArray FZ" (IA.indexIntArray FZ ia0 == 40)
    assertBool "indexIntArrayAt 2" (IA.indexIntArrayAt (Succ (Succ Zero)) (LESucc (LESucc (LESucc LEZero))) ia0 == 30)
    case (IA.mkIntIx 1 ia0, IA.mkIntIx 3 ia0) of
        (Just ix1, Just ix3) -> do
            assertBool "indexIntArrayIx 1" (IA.indexIntArrayIx ix1 ia0 == 25)
            let iaSwapped = swapIntInPlaceAndFreeze ix1 ix3 ia0
            assertBool "swapIntInPlaceAndFreeze" (IA.toListIntArray iaSwapped == [40, 10, 30, 25])
            assertBool "original intArray unchanged" (IA.toListIntArray ia0 == [40, 25, 30, 10])
        _ -> error "expected valid IntArray Ix"
    case IA.mkIntIx 4 ia0 of
        Nothing -> pure ()
        Just _ -> error "expected Nothing for IntArray out-of-bounds 4"
    case IA.mkIntIx (-1) ia0 of
        Nothing -> pure ()
        Just _ -> error "expected Nothing for IntArray negative index"
    let iaRep :: IA.IntArray N4
        iaRep = IA.replicateIntArray (Succ (Succ (Succ (Succ Zero)))) 7
    assertBool "replicateIntArray" (IA.toListIntArray iaRep == [7, 7, 7, 7])
    let iaTab :: IA.IntArray N4
        iaTab = IA.tabulateIxIntArray (Succ (Succ (Succ (Succ Zero)))) (\ix -> IA.ixToInt ix * 3)
    assertBool "tabulateIxIntArray" (IA.toListIntArray iaTab == [0, 3, 6, 9])
    let iaTabF :: IA.IntArray N4
        iaTabF =
            IA.tabulateIntArray
                (Succ (Succ (Succ (Succ Zero))))
                ( \case
                    FZ -> 100
                    FS FZ -> 200
                    FS (FS FZ) -> 300
                    FS (FS (FS FZ)) -> 400
                    FS (FS (FS (FS z))) -> case z of {}
                )
    assertBool "tabulateIntArray" (IA.toListIntArray iaTabF == [100, 200, 300, 400])
    assertBool "mapIntArray" (IA.toListIntArray (IA.mapIntArray (* 2) iaTab) == [0, 6, 12, 18])
    assertBool "zipWithIntArray" (IA.toListIntArray (IA.zipWithIntArray (+) ia0 iaTab) == [40, 28, 36, 19])
    assertBool "reverseIntArray" (IA.toListIntArray (IA.reverseIntArray ia0) == [10, 30, 25, 40])
    assertBool "updateIntArray" (IA.toListIntArray (IA.updateIntArray (FS FZ) 99 ia0) == [40, 99, 30, 10])
    let iaMod =
            IA.thawIntArray
                ia0
                ( \m0 ->
                    case IA.sizeMIntArray m0 of
                        (Ur sz, m1) ->
                            let m2 = IA.modifyMIntArrayIx (IA.finToIx (FS (FS FZ))) (+ sz) m1
                             in IA.freezeIntArray m2
                )
    assertBool "thawIntArray + size + modify + freeze" (IA.toListIntArray iaMod == [40, 25, 34, 10])

    -- Length-indexed appendArray, sliceArray, takeArray, dropArray, splitAtArray
    let aCat = appendArray a0 tab
    assertBool "appendArray length" (lengthArray aCat == 8)
    assertBool "appendArray toList" (toListArray aCat == [40, 25, 30, 10, 0, 3, 6, 9])
    let aSl = sliceArray (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (LESucc (LESucc (LESucc (LESucc (LESucc LEZero))))) aCat
    assertBool "sliceArray toList" (toListArray aSl == [30, 10, 0])
    assertBool "takeArray" (toListArray (takeArray (Succ (Succ (Succ Zero))) aCat) == [40, 25, 30])
    assertBool "dropArray" (toListArray (dropArray (Succ (Succ (Succ Zero))) aCat) == [10, 0, 3, 6, 9])
    case splitAtArray (Succ (Succ (Succ (Succ Zero)))) aCat of
        (aL, aR) -> assertBool "splitAtArray round-trip" (toListArray aL == toListArray a0 && toListArray aR == toListArray tab)

    -- Length-indexed appendIntArray, sliceIntArray, takeIntArray, dropIntArray, splitAtIntArray
    let iaCat = appendIntBench ia0 iaTab
    assertBool "appendIntArray length" (IA.lengthIntArray iaCat == 8)
    assertBool "appendIntArray toList" (IA.toListIntArray iaCat == [40, 25, 30, 10, 0, 3, 6, 9])
    let iaSl = sliceIntBench (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (LESucc (LESucc (LESucc (LESucc (LESucc LEZero))))) iaCat
    assertBool "sliceIntArray toList" (IA.toListIntArray iaSl == [30, 10, 0])
    assertBool "takeIntArray" (IA.toListIntArray (IA.takeIntArray (Succ (Succ (Succ Zero))) iaCat) == [40, 25, 30])
    assertBool "dropIntArray" (IA.toListIntArray (IA.dropIntArray (Succ (Succ (Succ Zero))) iaCat) == [10, 0, 3, 6, 9])
    case IA.splitAtIntArray (Succ (Succ (Succ (Succ Zero)))) iaCat of
        (iaL, iaR) -> assertBool "splitAtIntArray round-trip" (IA.toListIntArray iaL == IA.toListIntArray ia0 && IA.toListIntArray iaR == IA.toListIntArray iaTab)

    -- Dimension-indexed boxed Matrix and unboxed IntMatrix + linear MIntMatrix
    let bMat :: M.Matrix (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) Int
        bMat = M.tabulateIxMatrix (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (\ri ci -> ixToInt ri * 10 + ixToInt ci)
    assertBool "boxed Matrix dims" (M.rowsMatrix bMat == 2 && M.colsMatrix bMat == 3)
    assertBool "boxed Matrix rows" (M.toRowsMatrix bMat == [[0, 1, 2], [10, 11, 12]])
    assertBool "boxed Matrix index" (M.indexMatrix (FS FZ) (FS (FS FZ)) bMat == 12)
    assertBool "boxed Matrix transpose" (M.toRowsMatrix (M.transposeMatrix bMat) == [[0, 10], [1, 11], [2, 12]])
    assertBool "boxed Matrix map" (M.toRowsMatrix (M.mapMatrix (* 2) bMat) == [[0, 2, 4], [20, 22, 24]])
    assertBool "boxed Matrix zipWith" (M.toRowsMatrix (M.zipWithMatrix (+) bMat (M.replicateMatrix (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) 1)) == [[1, 2, 3], [11, 12, 13]])

    -- Unboxed IntMatrix: 2x3 * 3x2 = 2x2, identity, transpose, trace, matVecMul, linear thaw+modify+freeze
    let mA :: M.IntMatrix (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))
        mA = M.tabulateIxIntMatrix (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (\ri ci -> ixToInt ri * 3 + ixToInt ci + 1)
        mB :: M.IntMatrix (Succ (Succ (Succ Zero))) (Succ (Succ Zero))
        mB = M.tabulateIxIntMatrix (Succ (Succ (Succ Zero))) (Succ (Succ Zero)) (\ri ci -> ixToInt ri * 2 + ixToInt ci + 7)
        mProd = M.mulIntMatrix mA mB
        mId2 :: M.IntMatrix (Succ (Succ Zero)) (Succ (Succ Zero))
        mId2 = M.identityIntMatrix (Succ (Succ Zero))
        mId3 :: M.IntMatrix (Succ (Succ (Succ Zero))) (Succ (Succ (Succ Zero)))
        mId3 = M.identityIntMatrix (Succ (Succ (Succ Zero)))
    assertBool "IntMatrix A rows" (M.toRowsIntMatrix mA == [[1, 2, 3], [4, 5, 6]])
    assertBool "IntMatrix B rows" (M.toRowsIntMatrix mB == [[7, 8], [9, 10], [11, 12]])
    assertBool "IntMatrix A * B" (M.toRowsIntMatrix mProd == [[58, 64], [139, 154]])
    assertBool "IntMatrix A * I3 == A" (M.toRowsIntMatrix (M.mulIntMatrix mA mId3) == M.toRowsIntMatrix mA)
    assertBool "IntMatrix I2 * A == A" (M.toRowsIntMatrix (M.mulIntMatrix mId2 mA) == M.toRowsIntMatrix mA)
    assertBool "IntMatrix trace(A * B)" (M.traceIntMatrix mProd == 212)
    assertBool "IntMatrix trace(I3)" (M.traceIntMatrix mId3 == 3)
    assertBool "IntMatrix transpose(A)" (M.toRowsIntMatrix (M.transposeIntMatrix mA) == [[1, 4], [2, 5], [3, 6]])
    assertBool "IntMatrix add/sub/scale" (M.toRowsIntMatrix (M.subIntMatrix (M.scaleIntMatrix 3 mProd) (M.addIntMatrix mProd mProd)) == M.toRowsIntMatrix mProd)
    let v3 :: IA.IntArray (Succ (Succ (Succ Zero)))
        v3 = IA.tabulateIxIntArray (Succ (Succ (Succ Zero))) (\ix -> ixToInt ix + 1)
    assertBool "IntMatrix matVecMulInt" (IA.toListIntArray (M.matVecMulInt mA v3) == [14, 32])
    let mUpdated =
            M.thawIntMatrix
                mProd
                ( \mm0 ->
                    case (M.mkRowIx 1 mProd, M.mkColIx 0 mProd) of
                        (Just r1, Just c0) ->
                            let mm1 = M.modifyMIntMatrixIx r1 c0 (+ 1000) mm0
                             in M.freezeIntMatrix mm1
                        _ -> M.freezeIntMatrix mm0
                )
    assertBool "IntMatrix linear thaw + modify + freeze" (M.toRowsIntMatrix mUpdated == [[58, 64], [1139, 154]])
    assertBool "IntMatrix original unchanged" (M.toRowsIntMatrix mProd == [[58, 64], [139, 154]])
    assertBool "IntMatrix index" (M.indexIntMatrix (FS FZ) FZ mProd == 139)

    -- Domain-indexed bit-packed BitSet + linear MBitSet (including multi-word 130-bit domain)
    let bsEmpty :: BS.BitSet (130 :: Nat)
        bsEmpty = BS.emptyBitSet (130 :: Nat)
        bsFull :: BS.BitSet (130 :: Nat)
        bsFull = BS.fullBitSet (130 :: Nat)
    assertBool "BitSet capacity 130" (BS.capacityBitSet bsEmpty == 130)
    assertBool "BitSet empty null & popCount" (BS.nullBitSet bsEmpty && BS.popCountBitSet bsEmpty == 0)
    assertBool "BitSet full popCount 130" (not (BS.nullBitSet bsFull) && BS.popCountBitSet bsFull == 130)
    assertBool "BitSet complement empty == full" (BS.complementBitSet bsEmpty == bsFull)
    assertBool "BitSet complement full == empty" (BS.complementBitSet bsFull == bsEmpty)
    let mk130 :: Int -> BS.Ix (130 :: Nat)
        mk130 k = case BS.mkBitIx k bsEmpty of
            Just ix -> ix
            Nothing -> error "expected valid index in 0..129"
        i0 = mk130 0
        i63 = mk130 63
        i64 = mk130 64
        i127 = mk130 127
        i129 = mk130 129
        bsA = BS.fromIxListBitSet (130 :: Nat) [i0, i63, i64, i129]
        bsB = BS.fromIxListBitSet (130 :: Nat) [i63, i127, i129]
        bsUnion = BS.unionBitSet bsA bsB
        bsInter = BS.interBitSet bsA bsB
        bsDiff = BS.diffBitSet bsA bsB
        bsXor = BS.xorBitSet bsA bsB
    assertBool "BitSet mkBitIx out-of-bounds" (case BS.mkBitIx 130 bsEmpty of Nothing -> True; Just _ -> False)
    assertBool "BitSet A popCount" (BS.popCountBitSet bsA == 4)
    assertBool "BitSet A toIxList" (map ixToInt (BS.toIxListBitSet bsA) == [0, 63, 64, 129])
    assertBool "BitSet union" (map ixToInt (BS.toIxListBitSet bsUnion) == [0, 63, 64, 127, 129])
    assertBool "BitSet inter" (map ixToInt (BS.toIxListBitSet bsInter) == [63, 129])
    assertBool "BitSet diff" (map ixToInt (BS.toIxListBitSet bsDiff) == [0, 64])
    assertBool "BitSet xor" (map ixToInt (BS.toIxListBitSet bsXor) == [0, 64, 127])
    assertBool "BitSet subset" (BS.isSubsetBitSet bsInter bsA && BS.isSubsetBitSet bsA bsUnion && not (BS.isSubsetBitSet bsUnion bsA))
    assertBool "BitSet complement popCount" (BS.popCountBitSet (BS.complementBitSet bsA) == 126)
    assertBool "BitSet double complement" (BS.complementBitSet (BS.complementBitSet bsA) == bsA)
    let bsMut =
            BS.thawBitSet
                bsA
                ( \m0 ->
                    let m1 = BS.toggleMBitIx i63 (BS.setMBitIx i127 m0)
                     in case BS.readMBitIx i63 m1 of
                            (Ur b63, m2) ->
                                case b63 of
                                    False -> BS.freezeMBitSet (BS.clearMBitIx i0 m2)
                                    True -> BS.freezeMBitSet m2
                )
    assertBool "BitSet linear thaw/toggle/read/clear/freeze" (map ixToInt (BS.toIxListBitSet bsMut) == [64, 127, 129])
    assertBool "BitSet original unchanged" (map ixToInt (BS.toIxListBitSet bsA) == [0, 63, 64, 129])

    -- Positive-capacity-indexed linear circular RingBuffer (cap = 3): FIFO wraparound, overwrite, deque, clear
    let ringTrace :: (Int, Bool, Bool, Bool, Maybe Int, Maybe Int, Maybe Int, Maybe Int, [Int])
        ringTrace =
            RB.allocRing
                (3 :: Nat)
                (LESucc LEZero)
                ( \r0 ->
                    case RB.capacityRing r0 of
                        (Ur capVal, r1) ->
                            case RB.isEmptyRing r1 of
                                (Ur empty0, r2) ->
                                    case RB.pushBackRing (10 :: Int) r2 of
                                        (Ur _, r3) ->
                                            case RB.pushBackRing 20 r3 of
                                                (Ur _, r4) ->
                                                    case RB.pushBackRing 30 r4 of
                                                        (Ur _, r5) ->
                                                            case RB.isFullRing r5 of
                                                                (Ur full1, r6) ->
                                                                    case RB.pushBackRing 40 r6 of
                                                                        (Ur rej, r7) ->
                                                                            case RB.pushOverwriteRing 40 r7 of
                                                                                (Ur evict1, r8) ->
                                                                                    case RB.popFrontRing r8 of
                                                                                        (Ur pFront, r9) ->
                                                                                            case RB.pushFrontRing 15 r9 of
                                                                                                (Ur _, r10) ->
                                                                                                    case RB.peekBackRing r10 of
                                                                                                        (Ur pkBack, r11) ->
                                                                                                            case RB.indexRing 1 r11 of
                                                                                                                (Ur idx1, r12) ->
                                                                                                                    case RB.toListRing r12 of
                                                                                                                        Ur xs -> Ur (capVal, empty0, full1, rej, evict1, pFront, pkBack, idx1, xs)
                )
    assertBool
        "RingBuffer FIFO/overwrite/deque/index"
        (ringTrace == (3, True, True, False, Just 10, Just 20, Just 40, Just 30, [15, 30, 40]))
    let ringClearRes :: (Maybe Int, Int, [Int])
        ringClearRes =
            RB.allocRing
                (2 :: Nat)
                (LESucc LEZero)
                ( \r0 ->
                    case RB.pushBackRing (1 :: Int) r0 of
                        (Ur _, r1) ->
                            case RB.pushBackRing 2 r1 of
                                (Ur _, r2) ->
                                    let r3 = RB.clearRing r2
                                     in case RB.popBackRing r3 of
                                            (Ur emptyPop, r4) ->
                                                case RB.pushFrontRing 99 r4 of
                                                    (Ur _, r5) ->
                                                        case RB.lengthRing r5 of
                                                            (Ur lenAfter, r6) ->
                                                                case RB.toListRing r6 of
                                                                    Ur xs -> Ur (emptyPop, lenAfter, xs)
                )
    assertBool "RingBuffer clear + reuse" (ringClearRes == (Nothing, 1, [99]))

    -- Domain-indexed linear DisjointSet (union-find over 6 elements with path halving & union-by-rank)
    let ufResult :: (Int, Bool, Bool, Bool, Bool, Bool, Int, [Int])
        ufResult =
            DS.allocDisjointSet
                (6 :: Nat)
                ( \d0 ->
                    let e0, e1, e2, e3, e4, e5 :: Fin (6 :: Nat)
                        e0 = FZ
                        e1 = FS FZ
                        e2 = FS (FS FZ)
                        e3 = FS (FS (FS FZ))
                        e4 = FS (FS (FS (FS FZ)))
                        e5 = FS (FS (FS (FS (FS FZ))))
                     in case DS.numComponents d0 of
                            (Ur c0, d1) ->
                                case DS.unionFin e0 e1 d1 of
                                    (Ur m01, d2) ->
                                        case DS.unionFin e1 e2 d2 of
                                            (Ur m12, d3) ->
                                                case DS.unionFin e0 e2 d3 of
                                                    (Ur dup02, d4) ->
                                                        case DS.unionFin e3 e4 d4 of
                                                            (Ur _, d5) ->
                                                                case DS.sameSetFin e0 e2 d5 of
                                                                    (Ur same02, d6) ->
                                                                        case DS.sameSetFin e2 e3 d6 of
                                                                            (Ur same23, d7) ->
                                                                                case DS.numComponents d7 of
                                                                                    (Ur cEnd, d8) ->
                                                                                        case DS.unionFin e5 e5 d8 of
                                                                                            (Ur _, d9) ->
                                                                                                case DS.freezeComponents d9 of
                                                                                                    Ur roots -> Ur (c0, m01, m12, dup02, same02, same23, cEnd, IA.toListIntArray roots)
                )
    case ufResult of
        (c0, m01, m12, dup02, same02, same23, cEnd, roots) -> do
            assertBool "DisjointSet initial 6 components" (c0 == 6)
            assertBool "DisjointSet merges + duplicate" (m01 && m12 && not dup02)
            assertBool "DisjointSet sameSet checks" (same02 && not same23)
            assertBool "DisjointSet final 3 components" (cEnd == 3)
            assertBool
                "DisjointSet frozen roots partition {0,1,2}, {3,4}, {5}"
                ( case roots of
                    [r0, r1, r2, r3, r4, r5] -> r0 == r1 && r1 == r2 && r3 == r4 && r0 /= r3 && r0 /= r5 && r3 /= r5
                    _ -> False
                )

    -- Proof-producing edge-labeled ProofDisjointSet: LCA-trimmed paths, re-rooting orientation, and UnionChain
    let proofUfRes :: (Int, Int, Bool, Bool, Bool, Maybe [(DS.UnionDir, String)], Maybe [(DS.UnionDir, String)], Bool, Bool)
        proofUfRes =
            DS.allocProofDisjointSet
                (6 :: Nat)
                ( \p0 ->
                    let e0, e1, e2, e3, e4, e5 :: Fin (6 :: Nat)
                        e0 = FZ
                        e1 = FS FZ
                        e2 = FS (FS FZ)
                        e3 = FS (FS (FS FZ))
                        e4 = FS (FS (FS (FS FZ)))
                        e5 = FS (FS (FS (FS (FS FZ))))
                     in case DS.sizeProofDisjointSet p0 of
                            (Ur sz, p1) ->
                                case DS.unionWithLabelFin e0 e1 "e01" p1 of
                                    (Ur m01, p2) ->
                                        case DS.unionWithLabelFin e2 e1 "e21" p2 of
                                            (Ur m21, p3) ->
                                                case DS.unionWithLabelFin e3 e4 "e34" p3 of
                                                    (Ur _, p4) ->
                                                        case DS.unionWithLabelFin e4 e2 "e42" p4 of
                                                            (Ur _, p5) ->
                                                                case DS.unionWithLabelFin e0 e3 "dup" p5 of
                                                                    (Ur dup03, p6) ->
                                                                        case DS.numProofComponents p6 of
                                                                            (Ur comps, p7) ->
                                                                                case DS.findWithProofFin (6 :: Nat) e0 e3 p7 of
                                                                                    (Ur mbChain03, p8) ->
                                                                                        case DS.findWithProofFin (6 :: Nat) e3 e0 p8 of
                                                                                            (Ur mbChain30, p9) ->
                                                                                                case DS.findWithProofFin (6 :: Nat) e0 e0 p9 of
                                                                                                    (Ur mbRefl, p10) ->
                                                                                                        case DS.findWithProofFin (6 :: Nat) e0 e5 p10 of
                                                                                                            (Ur mbDisj, p11) ->
                                                                                                                case DS.consumeProofDisjointSet p11 of
                                                                                                                    Ur () ->
                                                                                                                        Ur
                                                                                                                            ( sz
                                                                                                                            , comps
                                                                                                                            , m01
                                                                                                                            , m21
                                                                                                                            , dup03
                                                                                                                            , fmap DS.chainLabels mbChain03
                                                                                                                            , fmap DS.chainLabels mbChain30
                                                                                                                            , case mbRefl of
                                                                                                                                Just DS.ChainRefl -> True
                                                                                                                                _ -> False
                                                                                                                            , case mbDisj of
                                                                                                                                Nothing -> True
                                                                                                                                Just _ -> False
                                                                                                                            )
                )
    case proofUfRes of
        (sz, comps, m01, m21, dup03, lbls03, lbls30, reflOk, disjOk) -> do
            assertBool "ProofDisjointSet size == 6" (sz == 6)
            assertBool "ProofDisjointSet comps == 2" (comps == 2)
            assertBool "ProofDisjointSet merges & dup" (m01 && m21 && not dup03)
            assertBool
                "ProofDisjointSet oriented proof 0 -> 3"
                (lbls03 == Just [(DS.UnionFwd, "e01"), (DS.UnionBwd, "e21"), (DS.UnionBwd, "e42"), (DS.UnionBwd, "e34")])
            assertBool
                "ProofDisjointSet reversed oriented proof 3 -> 0"
                (lbls30 == Just [(DS.UnionFwd, "e34"), (DS.UnionFwd, "e42"), (DS.UnionFwd, "e21"), (DS.UnionBwd, "e01")])
            assertBool "ProofDisjointSet reflexive proof" reflOk
            assertBool "ProofDisjointSet disjoint returns Nothing" disjOk

    -- Length-indexed zero-copy ByteSlice + linear MByteBuffer
    let bsHello :: Bytes.ByteSlice (5 :: Nat)
        bsHello = case Bytes.fromWord8ListExact (5 :: Nat) [104, 101, 108, 108, 111] of
            Just b -> b
            Nothing -> error "expected 5-byte slice"
        bsWorld :: Bytes.ByteSlice (5 :: Nat)
        bsWorld = case Bytes.fromWord8ListExact (5 :: Nat) [119, 111, 114, 108, 100] of
            Just b -> b
            Nothing -> error "expected 5-byte slice"
        bsCat = Bytes.appendBytes bsHello bsWorld
    assertBool "ByteSlice length" (Bytes.lengthBytes bsCat == 10)
    assertBool "ByteSlice toAsciiString" (Bytes.toAsciiString bsCat == "helloworld")
    let bsMid = Bytes.sliceBytes (3 :: Nat) (4 :: Nat) (LESucc (LESucc (LESucc (LESucc (LESucc (LESucc (LESucc LEZero))))))) bsCat
    assertBool "ByteSlice zero-copy slice" (Bytes.toAsciiString bsMid == "lowo")
    assertBool "ByteSlice copySliceBytes eq" (Bytes.copySliceBytes bsMid == bsMid && Bytes.hashBytes (Bytes.copySliceBytes bsMid) == Bytes.hashBytes bsMid)
    case Bytes.splitAtBytes (5 :: Nat) bsCat of
        (bL, bR) -> do
            assertBool "ByteSlice splitAt left == hello" (bL == bsHello)
            assertBool "ByteSlice splitAt right == world" (bR == bsWorld)
            assertBool "ByteSlice Ord hello < world" (bL < bR)
    assertBool "ByteSlice findWord8 'w'" (fmap ixToInt (Bytes.findWord8Bytes (119 :: Word8) bsCat) == Just 5)
    assertBool "ByteSlice indexWord8" (Bytes.indexWord8 (FS FZ) bsHello == 101)
    assertBool "ByteSlice foldl sum" (Bytes.foldlBytes (\acc w -> acc + fromIntegral w) (0 :: Int) bsHello == 532)
    case Bytes.fromAsciiString "abc" of
        Pair _ bsAbc -> assertBool "ByteSlice fromAsciiString" (Bytes.toAsciiString bsAbc == "abc")
    let bsUpd =
            Bytes.thawByteSlice
                bsHello
                ( \mb0 ->
                    case Bytes.mkByteIx 0 bsHello of
                        Just b0 -> Bytes.freezeMByteBuffer (Bytes.writeMWord8Ix b0 72 mb0)
                        Nothing -> Bytes.freezeMByteBuffer mb0
                )
    assertBool "ByteSlice linear thaw/write/freeze" (Bytes.toAsciiString bsUpd == "Hello" && Bytes.toAsciiString bsHello == "hello")

    -- Length-indexed RFC 3629 validated Utf8Text backed by zero-copy ByteSlice
    assertBool "Utf8Text empty" (Utf8.byteLengthUtf8 Utf8.emptyUtf8 == 0 && Utf8.charLengthUtf8 Utf8.emptyUtf8 == 0 && Utf8.toStringUtf8 Utf8.emptyUtf8 == "")
    case (Utf8.fromAsciiExactUtf8 (5 :: Nat) "hello", Utf8.fromAsciiExactUtf8 (6 :: Nat) " world") of
        (Just tHello, Just tWorld) -> do
            let tBoth = Utf8.appendUtf8 tHello tWorld
            assertBool "Utf8Text append byte/char length" (Utf8.byteLengthUtf8 tBoth == 11 && Utf8.charLengthUtf8 tBoth == 11)
            assertBool "Utf8Text isAscii" (Utf8.isAsciiUtf8 tBoth)
            assertBool "Utf8Text isPrefixOfUtf8" (Utf8.isPrefixOfUtf8 tHello tBoth && not (Utf8.isPrefixOfUtf8 tBoth tHello))
            assertBool "Utf8Text toString" (Utf8.toStringUtf8 tBoth == "hello world")
            assertBool "Utf8Text hash matches ByteSlice" (Utf8.hashUtf8 tBoth == Bytes.hashBytes (Utf8.asByteSliceUtf8 tBoth))
        _ -> error "expected valid ASCII Utf8Text"
    assertBool "Utf8Text fromAsciiExact rejects non-ASCII" (case Utf8.fromAsciiExactUtf8 (1 :: Nat) "\x00E9" of Nothing -> True; Just _ -> False)
    -- Multibyte 1/2/3/4-byte round-trip: 'A' (1), 'é' U+00E9 (2), '∀' U+2200 (3), '🚀' U+1F680 (4) => 10 bytes, 4 chars
    let sampleUnicode = "A\x00E9\x2200\x1F680"
    case Utf8.fromStringUtf8 sampleUnicode of
        Pair _ uTxt -> do
            assertBool "Utf8Text multibyte byteLength == 10" (Utf8.byteLengthUtf8 uTxt == 10)
            assertBool "Utf8Text multibyte charLength == 4" (Utf8.charLengthUtf8 uTxt == 4)
            assertBool "Utf8Text multibyte not ASCII" (not (Utf8.isAsciiUtf8 uTxt))
            assertBool "Utf8Text multibyte round-trip" (Utf8.toStringUtf8 uTxt == sampleUnicode)
            assertBool "Utf8Text validateUtf8 accepts valid multibyte" (case Utf8.validateUtf8 (Utf8.asByteSliceUtf8 uTxt) of Just u2 -> u2 == uTxt; Nothing -> False)
    -- RFC 3629 invalid byte sequences must all be rejected by validateUtf8
    let assertInvalidUtf8 label bs =
            case Bytes.fromWord8List bs of
                Pair _ sl ->
                    assertBool
                        ("Utf8Text rejects " <> label)
                        (case Utf8.validateUtf8 sl of Nothing -> True; Just _ -> False)
    assertInvalidUtf8 "stray continuation byte" [0x80]
    assertInvalidUtf8 "overlong 2-byte ASCII (C0 AF)" [0xC0, 0xAF]
    assertInvalidUtf8 "overlong 3-byte (E0 80 AF)" [0xE0, 0x80, 0xAF]
    assertInvalidUtf8 "UTF-16 surrogate U+D800 (ED A0 80)" [0xED, 0xA0, 0x80]
    assertInvalidUtf8 "UTF-16 surrogate U+DFFF (ED BF BF)" [0xED, 0xBF, 0xBF]
    assertInvalidUtf8 "overlong 4-byte (F0 80 80 AF)" [0xF0, 0x80, 0x80, 0xAF]
    assertInvalidUtf8 "above U+10FFFF (F4 90 80 80)" [0xF4, 0x90, 0x80, 0x80]
    assertInvalidUtf8 "truncated 3-byte sequence" [0xE2, 0x88]
    assertInvalidUtf8 "truncated 4-byte sequence" [0xF0, 0x9F, 0x9A]

    -- Capacity- and cursor-indexed linear ByteBuffer (writeWord8Buf, writeSliceBuf, writeUtf8Buf, fillWord8Buf, resetBuf, freezeBuf)
    let le16 :: forall {a :: Nat}. LE a (16 :: Nat) -> LE a (16 :: Nat)
        le16 x = x
        le10Of16 :: LE (10 :: Nat) (16 :: Nat)
        le10Of16 = LESucc (LESucc (LESucc (LESucc (LESucc (LESucc (LESucc (LESucc (LESucc (LESucc LEZero)))))))))
        le5Of16 :: LE (5 :: Nat) (16 :: Nat)
        le5Of16 = LESucc (LESucc (LESucc (LESucc (LESucc LEZero))))
        le6Of16 :: LE (6 :: Nat) (16 :: Nat)
        le6Of16 = LESucc (LESucc (LESucc (LESucc (LESucc (LESucc LEZero)))))
        le8Of16 :: LE (8 :: Nat) (16 :: Nat)
        le8Of16 = LESucc (LESucc (LESucc (LESucc (LESucc (LESucc (LESucc (LESucc LEZero)))))))
        le1Of16 :: LTNat Zero (16 :: Nat)
        le1Of16 = LESucc LEZero
    case Utf8.fromAsciiExactUtf8 (5 :: Nat) "hello" of
        Just uHello -> do
            let bufRes :: (Int, Int, Int, String)
                bufRes =
                    Buf.withByteBuffer
                        (16 :: Nat)
                        ( \b0 ->
                            let b1 = Buf.writeWord8Buf le1Of16 90 b0
                                bReset = Buf.resetBuf b1
                                b2 = Buf.writeUtf8Buf (le16 le5Of16) uHello bReset
                                b3 = Buf.writeWord8Buf le6Of16 33 b2
                                b4 = Buf.fillWord8Buf (2 :: Nat) le8Of16 42 b3
                                b5 = Buf.writeSliceBuf le10Of16 (Bytes.takeBytes (2 :: Nat) bsWorld) b4
                             in case Buf.posByteBuffer b5 of
                                    (Ur p, b6) ->
                                        case Buf.capByteBuffer b6 of
                                            (Ur c, b7) ->
                                                case Buf.remainingByteBuffer b7 of
                                                    (Ur remB, b8) ->
                                                        case Buf.freezeBuf b8 of
                                                            Ur frozen -> Ur (p, c, remB, Bytes.toAsciiString frozen)
                        )
            assertBool "ByteBuffer write/reset/utf8/fill/slice/freeze" (bufRes == (10, 16, 6, "hello!**wo"))
            let discarded :: ()
                discarded = Buf.withByteBuffer (4 :: Nat) Buf.consumeBuf
            assertBool "ByteBuffer consumeBuf" (discarded == ())
        Nothing -> error "expected valid 5-byte ASCII Utf8Text"

    -- Unified linear LArray & LIntArray + in-place worst-case O(n log n) heapsort & reverse
    let lArrRes :: (Int, [Int])
        lArrRes =
            LA.withLArray
                (3 :: Nat)
                (0 :: Int)
                ( \a ->
                    let a' = LA.writeLArray (FS (FS FZ)) 30 (LA.writeLArray (FS FZ) 20 (LA.writeLArray FZ 10 a))
                        a'' = LA.swapLArray FZ (FS (FS FZ)) a'
                     in case LA.readLArray FZ a'' of
                            (Ur firstVal, a''') ->
                                case LA.freezeLArray a''' of
                                    Ur frozen -> Ur (firstVal, toListArray frozen)
                )
    assertBool "LArray withLArray/write/swap/read/freeze" (lArrRes == (30, [30, 20, 10]))

    let unsorted8 :: IA.IntArray (8 :: Nat)
        unsorted8 =
            LA.withLIntArray
                (8 :: Nat)
                0
                ( \m0 ->
                    let vals = [42, -7, minBound, 15, 42, maxBound, 0, -7]
                        writeAll :: [Int] -> Int -> LA.LIntArray (8 :: Nat) %1 -> LA.LIntArray (8 :: Nat)
                        writeAll [] _ m = m
                        writeAll (v : vs) idx m =
                            case IA.mkIntIx idx (IA.replicateIntArray (8 :: Nat) 0) of
                                Just ix -> writeAll vs (idx + 1) (LA.writeLIntArrayIx ix v m)
                                Nothing -> m
                     in LA.freezeLIntArray (writeAll vals 0 m0)
                )
        sorted8 = LA.sortIntArray unsorted8
        expectedSorted8 = [minBound, -7, -7, 0, 15, 42, 42, maxBound]
    assertBool "LIntArray sortIntArray (duplicates + minBound/maxBound)" (IA.toListIntArray sorted8 == expectedSorted8)
    assertBool "LIntArray sortIntArray leaves original unchanged" (IA.toListIntArray unsorted8 == [42, -7, minBound, 15, 42, maxBound, 0, -7])
    let revAndCheck :: (Bool, Bool, [Int])
        revAndCheck =
            LA.thawLIntArray
                sorted8
                ( \m0 ->
                    case LA.isSortedLIntArray m0 of
                        (Ur wasSorted, m1) ->
                            let m2 = LA.reverseLIntArray m1
                             in case LA.isSortedLIntArray m2 of
                                    (Ur revSorted, m3) ->
                                        let m4 = LA.sortLIntArray m3
                                         in case LA.freezeLIntArray m4 of
                                                Ur finalArr -> Ur (wasSorted, revSorted, IA.toListIntArray finalArr)
                )
    assertBool "LIntArray isSorted/reverseLIntArray/re-sort" (revAndCheck == (True, False, expectedSorted8))
    assertBool "LIntArray sort empty (0)" (IA.toListIntArray (LA.sortIntArray (IA.replicateIntArray Zero 0)) == [])
    assertBool "LIntArray sort singleton (1)" (IA.toListIntArray (LA.sortIntArray (IA.replicateIntArray (1 :: Nat) 99)) == [99])

    putStrLn "dependent-array-laws: ok"
