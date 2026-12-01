{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

module Main (main) where

import Control.Concurrent (forkIO)
import Control.Concurrent.STM.Dependent (
    DTBQueue,
    DTMVar,
    InvTVar,
    atomically,
    capacityDTBQueue,
    flushDTBQueue,
    isEmptyDTBQueue,
    isEmptyDTMVar,
    isFullDTBQueue,
    lengthDTBQueue,
    newDTBQueueIO,
    newDTMVarIO,
    newEmptyDTMVarIO,
    newInvTVarIO,
    orElse,
    peekDTBQueue,
    putDTMVar,
    readDTBQueue,
    readDTMVar,
    readInvTVar,
    readInvTVarIO,
    swapDTMVar,
    takeDTMVar,
    tryPutDTMVar,
    tryReadDTBQueue,
    tryTakeDTMVar,
    tryWriteDTBQueue,
    waitUpdateInvTVar,
    writeDTBQueue,
 )
import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), plus (..))
import Data.Nat.Order.Dependent (decLE, ltZeroSucc)
import Data.Sigma.Dependent (Sigma (..))
import Data.Type.Equality.Dependent (U)
import Prelude (Bool (..), IO, Int, Maybe (..), String, error, otherwise, pure, putStrLn, (-), (<>), (==), (>>=))

assertBool :: String -> Bool -> IO ()
assertBool _ True = pure ()
assertBool label False = error ("Assertion failed: " <> label)

-- | Predicate witnessing that a natural number stays within @0 <= n <= limit@.
type WithinCap :: Nat -> Nat %U -> Type
type WithinCap limit = \n -> LE n limit

-- | Predicate witnessing a strictly positive natural number @0 < n@.
type PositiveNat :: Nat %U -> Type
type PositiveNat = \n -> LTNat Zero n

-- | Wait for an invariant-checked account to hold at least @Succ Zero@ above @Zero@, then withdraw one.
withdrawOneKeepingPositive :: InvTVar Nat PositiveNat -> IO Nat
withdrawOneKeepingPositive acc =
    atomically
        ( waitUpdateInvTVar
            acc
            ( \bal _ -> case bal of
                Zero -> Nothing
                Succ Zero -> Nothing
                Succ (Succ rest) -> Just (Succ rest, Pair (Succ rest) ltZeroSucc)
            )
        )

-- | Deposit one unit into a strictly positive account, preserving positivity.
depositOnePositive :: InvTVar Nat PositiveNat -> IO ()
depositOnePositive acc =
    atomically
        ( waitUpdateInvTVar
            acc
            (\bal _ -> Just ((), Pair (Succ bal) ltZeroSucc))
        )

-- | Produce integers @[1..count]@ into a bounded queue and signal completion on a 'DTMVar'.
producer :: forall {cap :: Nat}. DTBQueue cap Int -> DTMVar () -> Int -> Int -> IO ()
producer q done next end
    | next == end = atomically (putDTMVar done ())
    | otherwise = do
        atomically (writeDTBQueue q next)
        producer q done (next - (-1)) end

-- | Consume @count@ items from a bounded queue in FIFO order.
consumeN :: forall {cap :: Nat}. DTBQueue cap Int -> Int -> IO [Int]
consumeN _ 0 = pure []
consumeN q n = do
    x <- atomically (readDTBQueue q)
    xs <- consumeN q (n - 1)
    pure (x : xs)

main :: IO ()
main = do
    let one = Succ Zero
        two = Succ one
        three = Succ two
        four = Succ three

    -- 1. InvTVar with BoundedCap invariant: rejects updates exceeding cap, preserves LE witness
    capVar <- newInvTVarIO @(WithinCap three) one (LESucc LEZero)
    Pair initBal _ <- readInvTVarIO capVar
    assertBool "InvTVar initial balance" (initBal == one)
    stepped <-
        atomically
            ( waitUpdateInvTVar
                capVar
                ( \cur _ -> case decLE (Succ cur) three of
                    No _ -> Nothing
                    Yes le -> Just (Succ cur, Pair (Succ cur) le)
                )
            )
    assertBool "InvTVar bounded increment" (stepped == two)
    Pair afterInc _ <- atomically (readInvTVar capVar)
    assertBool "InvTVar balance after increment" (afterInc == two)

    -- 2. Concurrent InvTVar test: withdrawal blocks via retry until another thread deposits
    posAcc <- newInvTVarIO @PositiveNat one ltZeroSucc
    resultVar <- newEmptyDTMVarIO
    _ <- forkIO (withdrawOneKeepingPositive posAcc >>= \remBal -> atomically (putDTMVar resultVar remBal))
    depositOnePositive posAcc
    remBal <- atomically (takeDTMVar resultVar)
    assertBool "InvTVar concurrent retry wakeup" (remBal == one)
    Pair finalPos _ <- readInvTVarIO posAcc
    assertBool "InvTVar positivity preserved" (finalPos == one)

    -- 3. DTMVar single-thread, swap, and orElse fallback
    mv1 <- newEmptyDTMVarIO @Int
    mv2 <- newDTMVarIO @Int 42
    emptyBefore <- atomically (isEmptyDTMVar mv1)
    assertBool "DTMVar initially empty" emptyBefore
    valOrElse <- atomically (takeDTMVar mv1 `orElse` readDTMVar mv2)
    assertBool "DTMVar orElse fallback" (valOrElse == 42)
    putOk1 <- atomically (tryPutDTMVar mv1 10)
    putOk2 <- atomically (tryPutDTMVar mv1 20)
    assertBool "DTMVar tryPut succeeds once" (putOk1 == True)
    assertBool "DTMVar tryPut rejects full" (putOk2 == False)
    oldVal <- atomically (swapDTMVar mv1 99)
    assertBool "DTMVar swap returns old value" (oldVal == 10)
    taken <- atomically (tryTakeDTMVar mv1)
    assertBool "DTMVar tryTake gets swapped value" (taken == Just 99)

    -- 4. DTBQueue static positive capacity, bounds enforcement, peek, flush, and orElse
    q <- newDTBQueueIO @Int three ltZeroSucc
    assertBool "DTBQueue capacity" (capacityDTBQueue q == three)
    qEmpty <- atomically (isEmptyDTBQueue q)
    assertBool "DTBQueue initially empty" qEmpty
    w1 <- atomically (tryWriteDTBQueue q 10)
    w2 <- atomically (tryWriteDTBQueue q 20)
    w3 <- atomically (tryWriteDTBQueue q 30)
    w4 <- atomically (tryWriteDTBQueue q 40)
    assertBool "DTBQueue accepts up to cap" (w1 == True)
    assertBool "DTBQueue accepts 2nd" (w2 == True)
    assertBool "DTBQueue accepts 3rd" (w3 == True)
    assertBool "DTBQueue rejects 4th when full" (w4 == False)
    qFull <- atomically (isFullDTBQueue q)
    qLen <- atomically (lengthDTBQueue q)
    assertBool "DTBQueue isFull" qFull
    assertBool "DTBQueue length == 3" (qLen == three)
    frontPeek <- atomically (peekDTBQueue q)
    assertBool "DTBQueue peek oldest" (frontPeek == 10)
    drained <- atomically (flushDTBQueue q)
    assertBool "DTBQueue flush FIFO order" (drained == [10, 20, 30])
    emptyRead <- atomically (tryReadDTBQueue q)
    assertBool "DTBQueue tryRead empty" (emptyRead == Nothing)

    -- 5. Concurrent multi-threaded producer-consumer over capacity-3 DTBQueue (20 items)
    doneVar <- newEmptyDTMVarIO
    _ <- forkIO (producer q doneVar 1 21)
    received <- consumeN q 20
    () <- atomically (takeDTMVar doneVar)
    assertBool
        "DTBQueue concurrent 20-item FIFO handoff"
        (received == [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20])

    -- 6. DTBQueue orElse between an empty queue and a non-empty queue
    qAlt <- newDTBQueueIO @Nat four ltZeroSucc
    atomically (writeDTBQueue qAlt (plus two two))
    picked <- atomically (readDTBQueue q `orElse` (readDTBQueue qAlt >>= \n -> pure (case n of Zero -> 0; Succ _ -> 4)))
    assertBool "DTBQueue orElse fallback" (picked == 4)

    putStrLn "dependent-stm-laws: ok"
