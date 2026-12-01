{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}

{- | Dimension-indexed flat row-major matrices ('Matrix', 'IntMatrix') and
linear mutable unboxed matrices ('MIntMatrix') combining @-XDependentTypes@
dimension safety with @-XLinearTypes@ in-place updates and zero-copy safe
freezing.
-}
module Data.Matrix.Dependent (
    -- * Boxed dimension-indexed matrices
    Matrix,
    rowsMatrix,
    colsMatrix,
    replicateMatrix,
    tabulateIxMatrix,
    indexMatrix,
    indexMatrixIx,
    mapMatrix,
    zipWithMatrix,
    transposeMatrix,
    toRowsMatrix,

    -- * Unboxed Int dimension-indexed matrices
    IntMatrix,
    MIntMatrix,
    rowsIntMatrix,
    colsIntMatrix,
    mkRowIx,
    mkColIx,
    replicateIntMatrix,
    tabulateIxIntMatrix,
    identityIntMatrix,
    indexIntMatrix,
    indexIntMatrixIx,
    toRowsIntMatrix,

    -- * Unboxed Int matrix algebra
    mapIntMatrix,
    zipWithIntMatrix,
    addIntMatrix,
    subIntMatrix,
    scaleIntMatrix,
    transposeIntMatrix,
    traceIntMatrix,
    matVecMulInt,
    mulIntMatrix,

    -- * Linear mutable unboxed Int matrix operations
    allocIntMatrix,
    thawIntMatrix,
    readMIntMatrixIx,
    writeMIntMatrixIx,
    modifyMIntMatrixIx,
    freezeIntMatrix,
) where

import Data.Linear.Dependent (Ur)
import Data.Matrix.Dependent.Internal (
    IntMatrix,
    MIntMatrix,
    Matrix,
    addIntMatrix,
    allocMIntMatrix,
    colsIntMatrix,
    colsMatrix,
    freezeMIntMatrix,
    identityIntMatrix,
    indexIntMatrix,
    indexIntMatrixIx,
    indexMatrix,
    indexMatrixIx,
    mapIntMatrix,
    mapMatrix,
    matVecMulInt,
    mkColIx,
    mkRowIx,
    modifyMIntMatrixIx,
    mulIntMatrix,
    readMIntMatrixIx,
    replicateIntMatrix,
    replicateMatrix,
    rowsIntMatrix,
    rowsMatrix,
    scaleIntMatrix,
    subIntMatrix,
    tabulateIxIntMatrix,
    tabulateIxMatrix,
    thawIntMatrix,
    toRowsIntMatrix,
    toRowsMatrix,
    traceIntMatrix,
    transposeIntMatrix,
    transposeMatrix,
    writeMIntMatrixIx,
    zipWithIntMatrix,
    zipWithMatrix,
 )
import Data.Nat.Dependent (Nat)
import Prelude (Int)

-- | Allocate a linear mutable unboxed @r x c@ 'MIntMatrix' initialised with @initVal@.
allocIntMatrix ::
    forall b.
    foreach (r :: Nat) ->
    foreach (c :: Nat) ->
    Int ->
    (MIntMatrix r c %1 -> Ur b) %1 ->
    b
allocIntMatrix = allocMIntMatrix
{-# INLINE allocIntMatrix #-}

-- | Zero-copy safe freeze: consumes the unique 'MIntMatrix r c' and yields an immutable 'IntMatrix r c'.
freezeIntMatrix :: forall {r :: Nat} {c :: Nat}. MIntMatrix r c %1 -> Ur (IntMatrix r c)
freezeIntMatrix = freezeMIntMatrix
{-# INLINE freezeIntMatrix #-}
