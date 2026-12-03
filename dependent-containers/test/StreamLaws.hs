{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

module StreamLaws (streamLaws) where

import Control.Exception (ErrorCall, evaluate, try)
import Data.Nat.Dependent (Nat (..))
import Data.Stream.Dependent qualified as S
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude (Bool (..), Either (..), IO, Int, String, error, pure, (&&), (+), (<>), (==))

-- | Check finite observations and exercise proofs through the public module.
streamLaws :: IO ()
streamLaws = do
    let naturals = S.unfoldS (\x -> (x, x + 1)) (0 :: Int)
        odds = S.iterateS (+ 2) (1 :: Int)
        three = Succ (Succ (Succ Zero))
        lazyHead = S.unfoldS (\b -> (if b then (1 :: Int) else error "stream head", True)) False
    assert "unfold projections" (S.headS naturals == 0 && S.headS (S.tailS naturals) == 1)
    assert "iterate index" (S.nthS three odds == 7)
    assert "repeat prefix" (S.takeS three (S.repeatS True) == [True, True, True])
    assert "mapped and zipped prefix"
        (S.takeS three (S.zipWithS (,) odds (S.mapS (+ 10) naturals)) == [(1, 10), (3, 11), (5, 12)])
    assert "zero prefix is lazy" (S.takeS Zero (error "unused stream" :: S.Stream Int) == [])
    assert "tail leaves the first head unevaluated" (S.headS (S.tailS lazyHead) == 1)
    result <- try @ErrorCall (evaluate (S.headS lazyHead))
    case result of
        Left _ -> checkEvidence naturals
        Right _ -> error "Expected the first stream head to fail"
  where
    assert :: String -> Bool -> IO ()
    assert _ True = pure ()
    assert label False = error ("Stream law failed: " <> label)

    checkEvidence :: foreach (xs :: S.Stream Int) -> IO ()
    checkEvidence xs = do
        let one = Succ Zero
        case (S.takeSZero @xs, S.takeSSucc @Zero @xs, S.nthSZero @xs, S.nthSSucc @Zero @xs) of
            (Refl, Refl, Refl, Refl) -> pure ()
        let evidence = S.bisimRefl @xs
        case (S.bisimTake one evidence, S.bisimNth one evidence) of
            (Refl, Refl) -> pure ()
