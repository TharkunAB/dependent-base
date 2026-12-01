{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE ListTuplePuns #-}

module Main (main) where

import Data.Array.Dependent (
    Array,
    foldlArray,
    fromVecArray,
    indexArray,
    indexArrayAt,
    indexArrayIx,
    ixToInt,
    lengthArray,
    mapArray,
    mkIx,
    replicateArray,
    reverseArray,
    tabulateArray,
    tabulateIxArray,
    toListArray,
    toVecArray,
    updateArray,
    zipWithArray,
 )
import Data.Array.Mutable.Linear.Dependent qualified as MA
import Data.Fin.Dependent (Fin (..))
import Data.Linear.Dependent (LPair (..), Ur (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Vec.Dependent (Vec (..))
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
                    LPair (Ur v1) m5 ->
                        let m6 = MA.write (FS FZ) (v1 + 5) m5
                            m7 = MA.swap FZ (FS (FS (FS FZ))) m6
                         in MA.freeze m7
        )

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

    -- Vec <-> Array round-trip
    let v0 :: Vec Int N4
        v0 = VCons 1 (VCons 2 (VCons 3 (VCons 4 VNil)))
    let av :: Array N4 Int
        av = fromVecArray (Succ (Succ (Succ (Succ Zero)))) v0
    assertBool "fromVecArray" (toListArray av == [1, 2, 3, 4])
    assertBool "toVecArray" (toVecArray (Succ (Succ (Succ (Succ Zero)))) av == v0)

    -- Linear thaw + modifyIx + size + freeze
    let a1 =
            MA.thaw
                a0
                ( \m0 ->
                    case MA.size m0 of
                        LPair (Ur sz) m1 ->
                            let m2 = MA.modifyIx (MA.finToIx (FS (FS FZ))) (+ sz) m1
                             in MA.freeze m2
                )
    assertBool "thaw + size + modifyIx + freeze" (toListArray a1 == [40, 25, 34, 10])

    putStrLn "dependent-array-laws: ok"
