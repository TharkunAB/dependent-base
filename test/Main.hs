module Main (main) where

import DependentClient (checkDependentSuite)
import OrderLawsClient (checkOrderLaws)
import OrdinaryInteropClient (checkOrdinaryInterop)

main :: IO ()
main = do
    interopOk <- checkOrdinaryInterop
    orderLawsOk <- checkOrderLaws
    if interopOk && orderLawsOk && checkDependentSuite
        then pure ()
        else fail "dependent-base test suite failed"
