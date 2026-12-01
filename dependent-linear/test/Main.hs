{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE ListTuplePuns #-}

module Main (main) where

import Control.Linear.Protocol.Dependent (
    ackChannel,
    closeChannel,
    finishBudget,
    lModifyState,
    lReturn,
    linearBracket,
    mergeBudget,
    runLTrans,
    sendChannel,
    spendMany,
    spendOne,
    splitBudget,
    withBudget,
    withChannel,
    (>>>),
    (>>>=),
 )
import Control.Linear.Region.Dependent (
    allocHandle,
    checkinPool,
    checkoutPool,
    freeHandle,
    freeHandleDrop,
    modifyHandle,
    peekLease,
    readHandle,
    swapHandle,
    useLease,
    withPool,
    withRegion,
    withSubRegion,
    writeHandle,
 )
import Data.Fin.Dependent (Fin (..), absurdFinZero)
import Data.Functor.Linear qualified as DataFunctor
import Data.Linear.Dependent (
    Dupable (..),
    Movable (..),
    Ur (..),
    dup3,
    lift2,
    lseq,
    mapUr,
    swap,
    uncurry,
    unur,
 )
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import Data.Vec.Linear.Dependent (
    LVec (..),
    fromVecLVec,
    lAppendVec,
    lFoldlVec,
    lFoldrVec,
    lHeadVec,
    lMapVec,
    lModifyAtVec,
    lReplicateVec,
    lReverseVec,
    lSnocVec,
    lSplitAtVec,
    lSwapAtVec,
    lTabulateVec,
    lTailVec,
    lUnconsVec,
    lUnzipVec,
    lZipVec,
    lZipWithVec,
    toVecLVec,
 )
import Prelude hiding (uncurry)

assertBool :: String -> Bool -> IO ()
assertBool _ True = pure ()
assertBool label False = error ("Assertion failed: " <> label)

main :: IO ()
main = do
    -- Exercise linear-base re-exports and dependent-base bridge instances (Nat, Fin, LE, (:~:), Vec)
    assertBool "unur mapUr" (unur (mapUr (+ (1 :: Int)) (Ur 41)) == 42)
    assertBool "lift2 Ur" (unur (lift2 (+) (Ur (10 :: Int)) (Ur 32)) == 42)
    assertBool "linear swap" (unur (move (swap ((9 :: Int), False))) == (False, 9))
    assertBool "linear uncurry" (uncurry (\a b -> unur (lift2 (+) (move a) (move b))) ((3 :: Int), 4) == 7)
    assertBool "dup3 Nat" (unur (move (dup3 (2 :: Nat))) == ((2 :: Nat), 2, 2))
    assertBool "Consumable/Movable Fin" (lseq (FS FZ :: Fin (3 :: Nat)) (unur (move (FZ :: Fin (2 :: Nat))) == FZ))
    assertBool "Consumable/Dupable LE" (case dup2 (LESucc LEZero :: LE (1 :: Nat) (2 :: Nat)) of (a, b) -> lseq a (lseq b True))
    assertBool "Consumable/Movable Refl" (case move (Refl :: (2 :: Nat) :~: (2 :: Nat)) of Ur Refl -> True)
    let v2 :: Vec Int (2 :: Nat)
        v2 = VCons 10 (VCons 20 VNil)
    assertBool "Vec Movable & Dupable" (case dup2 v2 of (a, b) -> toListVec (unur (move a)) == [10, 20] && toListVec (unur (move b)) == [10, 20])

    -- Exercise Data.Vec.Linear.Dependent (LVec n a)
    let lv3 :: LVec (3 :: Nat) Int
        lv3 = LVCons 10 (LVCons 20 (LVCons 30 LVNil))
        v3Res = unur (toVecLVec (lReverseVec (DataFunctor.fmap (\x -> unur (mapUr (+ 1) (move x))) lv3)))
    assertBool "LVec Data.Functor.Linear.fmap + reverse + toVec" (toListVec v3Res == [31, 21, 11])
    let lvSwapRes :: (Int, [Int])
        lvSwapRes = case lSwapAtVec (FS FZ) 99 (LVCons (1 :: Int) (LVCons 2 (LVCons 3 LVNil))) of
            (old, v') -> case move old of
                Ur o -> case toVecLVec v' of
                    Ur vec -> (o, toListVec vec)
    assertBool "LVec lSwapAtVec" (lvSwapRes == (2, [1, 99, 3]))
    let lvModRes :: (Int, [Int])
        lvModRes = case lModifyAtVec (FS (FS FZ)) (\x -> case dup2 x of (a, b) -> (a, unur (mapUr (* 10) (move b)))) (LVCons (1 :: Int) (LVCons 2 (LVCons 3 LVNil))) of
            (old, v') -> case move old of
                Ur o -> case toVecLVec v' of
                    Ur vec -> (o, toListVec vec)
    assertBool "LVec lModifyAtVec" (lvModRes == (3, [1, 2, 30]))
    let lvApp = lAppendVec (LVCons (1 :: Int) (LVCons 2 LVNil)) (LVCons 3 (LVCons 4 LVNil))
        lvSplitRes :: ([Int], [Int])
        lvSplitRes = case lSplitAtVec (2 :: Nat) lvApp of
            (pre, suf) -> case (toVecLVec pre, toVecLVec suf) of
                (Ur vPre, Ur vSuf) -> (toListVec vPre, toListVec vSuf)
    assertBool "LVec append + splitAt" (lvSplitRes == ([1, 2], [3, 4]))
    let lvZipRes :: ([Int], [Bool])
        lvZipRes = case lUnzipVec (lZipVec (LVCons (1 :: Int) (LVCons 2 LVNil)) (LVCons True (LVCons False LVNil))) of
            (va, vb) -> case (toVecLVec va, toVecLVec vb) of
                (Ur a', Ur b') -> (toListVec a', toListVec b')
    assertBool "LVec zip + unzip" (lvZipRes == ([1, 2], [True, False]))
    let lvZipWith = unur (toVecLVec (lZipWithVec (\a b -> unur (lift2 (+) (move a) (move b))) (LVCons (10 :: Int) (LVCons 20 LVNil)) (LVCons 1 (LVCons 2 LVNil))))
    assertBool "LVec zipWith" (toListVec lvZipWith == [11, 22])
    let lvTab =
            unur
                ( toVecLVec
                    ( lTabulateVec
                        (3 :: Nat)
                        ( \case
                            FZ -> (0 :: Int)
                            FS FZ -> 10
                            FS (FS FZ) -> 20
                            FS (FS (FS i)) -> absurdFinZero i
                        )
                    )
                )
    assertBool "LVec tabulate" (toListVec lvTab == [0, 10, 20])
    let lvRep = unur (toVecLVec (lMapVec unur (lReplicateVec (3 :: Nat) (Ur (7 :: Int)))))
    assertBool "LVec replicate" (toListVec lvRep == [7, 7, 7])
    let lvFromVec = unur (toVecLVec (lMapVec unur (fromVecLVec (VCons (5 :: Int) (VCons 6 VNil)))))
    assertBool "LVec fromVecLVec" (toListVec lvFromVec == [5, 6])
    let foldSum = unur (move (lFoldlVec (\acc x -> unur (lift2 (+) (move acc) (move x))) (0 :: Int) (LVCons 1 (LVCons 2 (LVCons 3 LVNil)))))
        foldProd = unur (move (lFoldrVec (\x acc -> unur (lift2 (*) (move x) (move acc))) (1 :: Int) (LVCons 2 (LVCons 3 (LVCons 4 LVNil)))))
    assertBool "LVec foldl & foldr" (foldSum == 6 && foldProd == 24)
    assertBool "LVec head/tail/uncons/snoc" $
        unur (move (lHeadVec (LVCons (1 :: Int) (LVCons 2 LVNil)))) == 1
            && toListVec (unur (toVecLVec (lTailVec (lSnocVec (LVCons (1 :: Int) LVNil) 2)))) == [2]
            && uncurry (\h t -> lseq t (unur (move h))) (lUnconsVec (LVCons (9 :: Int) LVNil)) == 9

    -- Exercise Control.Linear.Protocol.Dependent (Budget, LTrans, LinearChannel, linearBracket)
    let budgetOk :: Bool
        budgetOk =
            withBudget
                (5 :: Nat)
                ( \b5 ->
                    case splitBudget (2 :: Nat) b5 of
                        (b2, b3) ->
                            let b1 = spendOne b2
                                b4 = mergeBudget b1 b3
                                b0 = spendMany (4 :: Nat) b4
                             in case finishBudget b0 of
                                    () -> Ur True
                )
    assertBool "Budget split/spend/merge/finish" budgetOk

    let transOk :: Int
        transOk =
            withBudget
                (3 :: Nat)
                ( \b3 ->
                    let prog =
                            lModifyState spendOne
                                >>> lModifyState (spendMany (2 :: Nat))
                                >>> lReturn (Ur (42 :: Int))
                                >>>= (\urVal -> lReturn urVal)
                     in case runLTrans prog b3 of
                            (Ur v, b0) -> case finishBudget b0 of
                                () -> Ur v
                )
    assertBool "LTrans indexed budget protocol" (transOk == 42)

    let chanRes :: Maybe Int
        chanRes =
            withChannel
                ( \ch0 ->
                    let ch1 = sendChannel (77 :: Int) ch0
                     in case ackChannel ch1 of
                            (Ur mv, chClosed) -> case closeChannel chClosed of
                                () -> Ur mv
                )
    assertBool "LinearChannel Ready -> Sent -> Closed" (chanRes == Just 77)

    let bracketRes :: Maybe Int
        bracketRes =
            withChannel
                ( \ch0 ->
                    let ch1 = sendChannel (123 :: Int) ch0
                     in linearBracket closeChannel ackChannel ch1
                )
    assertBool "linearBracket" (bracketRes == Just 123)

    -- Exercise Control.Linear.Region.Dependent (leak-free Region/Handle + conservation Pool/Lease)
    let regionRes :: (Int, Int, Int)
        regionRes =
            withRegion
                ( \r0 ->
                    case allocHandle (10 :: Int) r0 of
                        (h1, r1) ->
                            case allocHandle (20 :: Int) r1 of
                                (h2, r2) ->
                                    case readHandle h1 of
                                        (Ur a0, h1') ->
                                            case modifyHandle (\x -> case dup2 x of (p, q) -> (move p, unur (mapUr (* 2) (move q)))) h2 of
                                                (Ur b0, h2') ->
                                                    case swapHandle 99 (writeHandle 15 h1') of
                                                        (oldH1, h1''') ->
                                                            case move oldH1 of
                                                                Ur oldVal ->
                                                                    case withSubRegion r2 (\sr0 -> case allocHandle (7 :: Int) sr0 of (sh, sr1) -> case freeHandle sh sr1 of (sv, sr2) -> (move sv, sr2)) of
                                                                        (Ur subVal, r2') ->
                                                                            case freeHandle h2' (freeHandleDrop h1''' r2') of
                                                                                (finalH2, r0') ->
                                                                                    case move finalH2 of
                                                                                        Ur finalVal -> (Ur (a0 + oldVal, b0 + finalVal, subVal), r0')
                )
    assertBool "Region alloc/read/write/modify/swap/subRegion/free" (regionRes == (25, 60, 7))

    let poolRes :: (Int, [Int])
        poolRes =
            case withPool
                (LVCons (10 :: Int) (LVCons 20 LVNil))
                ( \p0 ->
                    case checkoutPool p0 of
                        (l1, p1) ->
                            case checkoutPool p1 of
                                (l2, p2) ->
                                    case peekLease l1 of
                                        (Ur pv1, l1') ->
                                            case useLease (\x -> case dup2 x of (p, q) -> (move p, unur (mapUr (+ 5) (move q)))) l2 of
                                                (Ur pv2, l2') ->
                                                    (Ur (pv1 + pv2), checkinPool l1' (checkinPool l2' p2))
                ) of
                (Ur total, vecOut) -> (total, toListVec (unur (toVecLVec vecOut)))
    assertBool "Pool checkout/peek/use/checkin preserves all entries" (poolRes == (30, [10, 25]))

    putStrLn "dependent-linear-laws: ok"
