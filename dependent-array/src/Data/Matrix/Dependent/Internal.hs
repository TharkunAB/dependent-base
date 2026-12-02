{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Trusted primop core for dimension-indexed flat row-major matrices:
boxed 'Matrix' backed by 'Array#' and unboxed 'IntMatrix' / linear mutable
'MIntMatrix' backed by 'ByteArray#' / 'MutableByteArray#', with zero runtime
bounds checks and zero-copy safe freezing.
-}
module Data.Matrix.Dependent.Internal (
    -- * Boxed dimension-indexed matrices
    Matrix (..),
    rowsMatrix,
    colsMatrix,
    replicateMatrix,
    tabulateIxMatrix,
    indexMatrixIx,
    indexMatrix,
    mapMatrix,
    zipWithMatrix,
    transposeMatrix,
    toRowsMatrix,

    -- * Unboxed Int dimension-indexed matrices
    IntMatrix (..),
    MIntMatrix (..),
    rowsIntMatrix,
    colsIntMatrix,
    mkRowIx,
    mkColIx,
    indexIntMatrixIx,
    indexIntMatrix,
    toRowsIntMatrix,

    -- * Linear mutable unboxed Int matrices
    allocMIntMatrix,
    thawIntMatrix,
    readMIntMatrixIx,
    writeMIntMatrixIx,
    modifyMIntMatrixIx,
    freezeMIntMatrix,

    -- * Unboxed Int matrix builders and algebra
    replicateIntMatrix,
    tabulateIxIntMatrix,
    identityIntMatrix,
    mapIntMatrix,
    zipWithIntMatrix,
    addIntMatrix,
    subIntMatrix,
    scaleIntMatrix,
    transposeIntMatrix,
    traceIntMatrix,
    matVecMulInt,
    mulIntMatrix,
) where

import Data.Array.Dependent.Internal (Ix (..), finToIx, natToInt#)
import Data.Array.Int.Dependent.Internal (IntArray (..))
import Data.Fin.Dependent (Fin)
import Data.Kind (Type)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (Nat)
import Foreign.Storable (sizeOf)
import GHC.Exts (
    Array#,
    ByteArray#,
    Int (..),
    Int#,
    MutableArray#,
    MutableByteArray#,
    RealWorld,
    State#,
    copyByteArray#,
    indexArray#,
    indexIntArray#,
    newArray#,
    newByteArray#,
    readIntArray#,
    runRW#,
    unsafeFreezeArray#,
    unsafeFreezeByteArray#,
    writeArray#,
    writeIntArray#,
    (*#),
    (+#),
    (-#),
    (<#),
    (==#),
    (>=#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Maybe (..), otherwise, ($))

{- Note [Trusted flat row-major matrix primop boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Both 'Matrix r c a' (backed by 'Array# a') and 'IntMatrix r c' (backed by
'ByteArray#') store their elements in a single contiguous row-major flat buffer
of length @rows# *# cols#@.

1. Dimension invariant: @rows# == natToInt# r@ and @cols# == natToInt# c@, and
   every buffer has exact length @rows# *# cols#@ elements.
2. Bounds-free 2D indexing: because @Ix r@ satisfies @0 <= i < rows#@ and
   @Ix c@ satisfies @0 <= j < cols#@, the flat offset @i# *# cols# +# j#@ lies
   strictly within @[0, rows# *# cols#)@ with zero runtime bounds checks.
3. Dimension-checked matrix multiplication: 'mulIntMatrix' requires matching
   inner dimension @k :: Nat@ in its type @IntMatrix m k -> IntMatrix k n ->
   IntMatrix m n@ and executes as a flat unboxed @Int#@ triple loop directly
   over @indexIntArray#@ and @writeIntArray#@, ending in zero-copy
   'unsafeFreezeByteArray#'.
-}

-- | Convert an element count to a byte count for 'Int' storage.
intBytes# :: Int# -> Int#
intBytes# n# = case sizeOf (0 :: Int) of
    I# sz# -> n# *# sz#
{-# INLINE intBytes# #-}

-- | Immutable boxed row-major matrix of static dimensions @r@ by @c@.
type role Matrix nominal nominal representational
data Matrix (r :: Nat) (c :: Nat) (a :: Type) = UnsafeMkMatrix Int# Int# (Array# a)

-- | Immutable unboxed 'Int' row-major matrix of static dimensions @r@ by @c@.
type role IntMatrix nominal nominal
data IntMatrix (r :: Nat) (c :: Nat) = UnsafeMkIntMatrix Int# Int# ByteArray#

-- | Linearly owned mutable unboxed 'Int' matrix of static dimensions @r@ by @c@.
type role MIntMatrix nominal nominal
data MIntMatrix (r :: Nat) (c :: Nat) where
    UnsafeMkMIntMatrix :: Int# -> Int# -> MutableByteArray# RealWorld -> MIntMatrix r c

-- | Number of rows of a boxed 'Matrix'.
rowsMatrix :: forall {r :: Nat} {c :: Nat} a. Matrix r c a -> Int
rowsMatrix (UnsafeMkMatrix r# _ _) = I# r#
{-# INLINE rowsMatrix #-}

-- | Number of columns of a boxed 'Matrix'.
colsMatrix :: forall {r :: Nat} {c :: Nat} a. Matrix r c a -> Int
colsMatrix (UnsafeMkMatrix _ c# _) = I# c#
{-# INLINE colsMatrix #-}

-- | Construct a boxed @r x c@ matrix filled with @x@.
replicateMatrix ::
    forall a.
    foreach (r :: Nat) ->
    foreach (c :: Nat) ->
    a ->
    Matrix r c a
replicateMatrix r c x =
    let !r# = natToInt# r
        !c# = natToInt# c
        !total# = r# *# c#
     in runRW# $ \s0 ->
            case newArray# total# x s0 of
                (# s1, ma# #) -> case unsafeFreezeArray# ma# s1 of
                    (# _, arr# #) -> UnsafeMkMatrix r# c# arr#

-- | Construct a boxed @r x c@ matrix by evaluating @f@ at every @(Ix r, Ix c)@.
tabulateIxMatrix ::
    forall a.
    foreach (r :: Nat) ->
    foreach (c :: Nat) ->
    (Ix r -> Ix c -> a) ->
    Matrix r c a
tabulateIxMatrix r c f =
    let !r# = natToInt# r
        !c# = natToInt# c
        !total# = r# *# c#
     in runRW# $ \s0 ->
            case newArray# total# (unsafeCoerce () :: a) s0 of
                (# s1, ma# #) -> case fillRows ma# 0# s1 of
                    s2 -> case unsafeFreezeArray# ma# s2 of
                        (# _, arr# #) -> UnsafeMkMatrix r# c# arr#
  where
    fillRows :: MutableArray# RealWorld a -> Int# -> State# RealWorld -> State# RealWorld
    fillRows ma# i# s
        | 1# <- i# <# natToInt# r =
            case fillCols ma# i# (i# *# natToInt# c) 0# s of
                s' -> fillRows ma# (i# +# 1#) s'
        | otherwise = s

    fillCols :: MutableArray# RealWorld a -> Int# -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    fillCols ma# i# base# j# s
        | 1# <- j# <# natToInt# c =
            case writeArray# ma# (base# +# j#) (f (UnsafeMkIx i#) (UnsafeMkIx j#)) s of
                s' -> fillCols ma# i# base# (j# +# 1#) s'
        | otherwise = s

-- | Total O(1) lookup in a boxed 'Matrix' with zero runtime bounds checks.
indexMatrixIx :: forall {r :: Nat} {c :: Nat} a. Ix r -> Ix c -> Matrix r c a -> a
indexMatrixIx (UnsafeMkIx i#) (UnsafeMkIx j#) (UnsafeMkMatrix _ c# arr#) =
    case indexArray# arr# (i# *# c# +# j#) of
        (# x #) -> x
{-# INLINE indexMatrixIx #-}

-- | Total lookup in a boxed 'Matrix' addressed by 'Fin' coordinates.
indexMatrix :: forall {r :: Nat} {c :: Nat} a. Fin r -> Fin c -> Matrix r c a -> a
indexMatrix i j = indexMatrixIx (finToIx i) (finToIx j)
{-# INLINE indexMatrix #-}

-- | Map a function over every entry of a boxed 'Matrix', preserving dimensions.
mapMatrix :: forall {r :: Nat} {c :: Nat} a b. (a -> b) -> Matrix r c a -> Matrix r c b
mapMatrix f (UnsafeMkMatrix r# c# src#) =
    runRW# $ \s0 ->
        case newArray# total# (unsafeCoerce () :: b) s0 of
            (# s1, dst# #) -> case go dst# 0# s1 of
                s2 -> case unsafeFreezeArray# dst# s2 of
                    (# _, arr# #) -> UnsafeMkMatrix r# c# arr#
  where
    !total# = r# *# c#
    go :: MutableArray# RealWorld b -> Int# -> State# RealWorld -> State# RealWorld
    go dst# idx# s
        | 1# <- idx# <# total# =
            case indexArray# src# idx# of
                (# x #) -> case writeArray# dst# idx# (f x) s of
                    s' -> go dst# (idx# +# 1#) s'
        | otherwise = s

-- | Combine two equal-dimension boxed matrices elementwise without runtime dimension checks.
zipWithMatrix ::
    forall {r :: Nat} {c :: Nat} a b d.
    (a -> b -> d) ->
    Matrix r c a ->
    Matrix r c b ->
    Matrix r c d
zipWithMatrix f (UnsafeMkMatrix r# c# a#) (UnsafeMkMatrix _ _ b#) =
    runRW# $ \s0 ->
        case newArray# total# (unsafeCoerce () :: d) s0 of
            (# s1, dst# #) -> case go dst# 0# s1 of
                s2 -> case unsafeFreezeArray# dst# s2 of
                    (# _, arr# #) -> UnsafeMkMatrix r# c# arr#
  where
    !total# = r# *# c#
    go :: MutableArray# RealWorld d -> Int# -> State# RealWorld -> State# RealWorld
    go dst# idx# s
        | 1# <- idx# <# total# =
            case indexArray# a# idx# of
                (# x #) -> case indexArray# b# idx# of
                    (# y #) -> case writeArray# dst# idx# (f x y) s of
                        s' -> go dst# (idx# +# 1#) s'
        | otherwise = s

-- | Transpose an @r x c@ boxed matrix into a @c x r@ boxed matrix.
transposeMatrix :: forall {r :: Nat} {c :: Nat} a. Matrix r c a -> Matrix c r a
transposeMatrix (UnsafeMkMatrix r# c# src#) =
    let !total# = r# *# c#
     in runRW# $ \s0 ->
            case newArray# total# (unsafeCoerce () :: a) s0 of
                (# s1, dst# #) -> case goRow dst# 0# s1 of
                    s2 -> case unsafeFreezeArray# dst# s2 of
                        (# _, arr# #) -> UnsafeMkMatrix c# r# arr#
  where
    goRow :: MutableArray# RealWorld a -> Int# -> State# RealWorld -> State# RealWorld
    goRow dst# i# s
        | 1# <- i# <# r# =
            case goCol dst# i# (i# *# c#) 0# s of
                s' -> goRow dst# (i# +# 1#) s'
        | otherwise = s

    goCol :: MutableArray# RealWorld a -> Int# -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    goCol dst# i# rowBase# j# s
        | 1# <- j# <# c# =
            case indexArray# src# (rowBase# +# j#) of
                (# x #) -> case writeArray# dst# (j# *# r# +# i#) x s of
                    s' -> goCol dst# i# rowBase# (j# +# 1#) s'
        | otherwise = s

-- | Export a boxed 'Matrix' as a list of rows.
toRowsMatrix :: forall {r :: Nat} {c :: Nat} a. Matrix r c a -> [[a]]
toRowsMatrix (UnsafeMkMatrix r# c# arr#) = goRow 0#
  where
    goRow :: Int# -> [[a]]
    goRow i#
        | 1# <- i# <# r# = goCol (i# *# c#) 0# : goRow (i# +# 1#)
        | otherwise = []

    goCol :: Int# -> Int# -> [a]
    goCol base# j#
        | 1# <- j# <# c# = case indexArray# arr# (base# +# j#) of
            (# x #) -> x : goCol base# (j# +# 1#)
        | otherwise = []

-- | Number of rows of an unboxed 'IntMatrix'.
rowsIntMatrix :: forall {r :: Nat} {c :: Nat}. IntMatrix r c -> Int
rowsIntMatrix (UnsafeMkIntMatrix r# _ _) = I# r#
{-# INLINE rowsIntMatrix #-}

-- | Number of columns of an unboxed 'IntMatrix'.
colsIntMatrix :: forall {r :: Nat} {c :: Nat}. IntMatrix r c -> Int
colsIntMatrix (UnsafeMkIntMatrix _ c# _) = I# c#
{-# INLINE colsIntMatrix #-}

-- | Bounds-check a runtime 'Int' once to obtain a reusable row index 'Ix r'.
mkRowIx :: forall {r :: Nat} {c :: Nat}. Int -> IntMatrix r c -> Maybe (Ix r)
mkRowIx (I# i#) (UnsafeMkIntMatrix r# _ _)
    | 1# <- i# >=# 0#
    , 1# <- i# <# r# =
        Just (UnsafeMkIx i#)
    | otherwise = Nothing
{-# INLINE mkRowIx #-}

-- | Bounds-check a runtime 'Int' once to obtain a reusable column index 'Ix c'.
mkColIx :: forall {r :: Nat} {c :: Nat}. Int -> IntMatrix r c -> Maybe (Ix c)
mkColIx (I# j#) (UnsafeMkIntMatrix _ c# _)
    | 1# <- j# >=# 0#
    , 1# <- j# <# c# =
        Just (UnsafeMkIx j#)
    | otherwise = Nothing
{-# INLINE mkColIx #-}

-- | Total O(1) unboxed lookup in an 'IntMatrix' with zero runtime bounds checks.
indexIntMatrixIx :: forall {r :: Nat} {c :: Nat}. Ix r -> Ix c -> IntMatrix r c -> Int
indexIntMatrixIx (UnsafeMkIx i#) (UnsafeMkIx j#) (UnsafeMkIntMatrix _ c# ba#) =
    I# (indexIntArray# ba# (i# *# c# +# j#))
{-# INLINE indexIntMatrixIx #-}

-- | Total lookup in an 'IntMatrix' addressed by 'Fin' coordinates.
indexIntMatrix :: forall {r :: Nat} {c :: Nat}. Fin r -> Fin c -> IntMatrix r c -> Int
indexIntMatrix i j = indexIntMatrixIx (finToIx i) (finToIx j)
{-# INLINE indexIntMatrix #-}

-- | Export an 'IntMatrix' as a list of rows.
toRowsIntMatrix :: forall {r :: Nat} {c :: Nat}. IntMatrix r c -> [[Int]]
toRowsIntMatrix (UnsafeMkIntMatrix r# c# ba#) = goRow 0#
  where
    goRow :: Int# -> [[Int]]
    goRow i#
        | 1# <- i# <# r# = goCol (i# *# c#) 0# : goRow (i# +# 1#)
        | otherwise = []

    goCol :: Int# -> Int# -> [Int]
    goCol base# j#
        | 1# <- j# <# c# = I# (indexIntArray# ba# (base# +# j#)) : goCol base# (j# +# 1#)
        | otherwise = []

fillMIntLoop# ::
    MutableByteArray# RealWorld ->
    Int# ->
    Int# ->
    Int# ->
    State# RealWorld ->
    State# RealWorld
fillMIntLoop# mba# v# total# idx# s
    | 1# <- idx# <# total# =
        case writeIntArray# mba# idx# v# s of
            s' -> fillMIntLoop# mba# v# total# (idx# +# 1#) s'
    | otherwise = s

-- | Linearly allocate an unboxed @r x c@ 'MIntMatrix' initialised with @initVal@.
allocMIntMatrix ::
    forall b.
    foreach (r :: Nat) ->
    foreach (c :: Nat) ->
    Int ->
    (MIntMatrix r c %1 -> Ur b) %1 ->
    b
allocMIntMatrix r c (I# v#) k =
    let !r# = natToInt# r
        !c# = natToInt# c
        !total# = r# *# c#
        !mmat =
            runRW# $ \s0 ->
                case newByteArray# (intBytes# total#) s0 of
                    (# s1, mba# #) -> case fillMIntLoop# mba# v# total# 0# s1 of
                        _ -> UnsafeMkMIntMatrix r# c# mba#
     in case k mmat of
            Ur res -> res
{-# INLINE allocMIntMatrix #-}

-- | Copy an immutable 'IntMatrix' into a fresh linearly owned 'MIntMatrix'.
thawIntMatrix ::
    forall {r :: Nat} {c :: Nat} b.
    IntMatrix r c ->
    (MIntMatrix r c %1 -> Ur b) %1 ->
    b
thawIntMatrix (UnsafeMkIntMatrix r# c# src#) k =
    let !bytes# = intBytes# (r# *# c#)
        !mmat =
            runRW# $ \s0 ->
                case newByteArray# bytes# s0 of
                    (# s1, dst# #) -> case copyByteArray# src# 0# dst# 0# bytes# s1 of
                        _ -> UnsafeMkMIntMatrix r# c# dst#
     in case k mmat of
            Ur res -> res
{-# INLINE thawIntMatrix #-}

-- | Read an unboxed 'Int' from a linear 'MIntMatrix' with zero runtime bounds checks.
readMIntMatrixIx ::
    forall {r :: Nat} {c :: Nat}.
    Ix r ->
    Ix c ->
    MIntMatrix r c %1 ->
    (Ur Int, MIntMatrix r c)
readMIntMatrixIx (UnsafeMkIx i#) (UnsafeMkIx j#) (UnsafeMkMIntMatrix r# c# mba#) =
    runRW# $ \s0 ->
        case readIntArray# mba# (i# *# c# +# j#) s0 of
            (# _, v# #) -> (Ur (I# v#), UnsafeMkMIntMatrix r# c# mba#)
{-# INLINE readMIntMatrixIx #-}

-- | Write an unboxed 'Int' into a linear 'MIntMatrix' in place with zero runtime bounds checks.
writeMIntMatrixIx ::
    forall {r :: Nat} {c :: Nat}.
    Ix r ->
    Ix c ->
    Int ->
    MIntMatrix r c %1 ->
    MIntMatrix r c
writeMIntMatrixIx (UnsafeMkIx i#) (UnsafeMkIx j#) (I# v#) (UnsafeMkMIntMatrix r# c# mba#) =
    runRW# $ \s0 ->
        case writeIntArray# mba# (i# *# c# +# j#) v# s0 of
            _ -> UnsafeMkMIntMatrix r# c# mba#
{-# INLINE writeMIntMatrixIx #-}

-- | Update one entry of a linear 'MIntMatrix' in place using @f@.
modifyMIntMatrixIx ::
    forall {r :: Nat} {c :: Nat}.
    Ix r ->
    Ix c ->
    (Int -> Int) ->
    MIntMatrix r c %1 ->
    MIntMatrix r c
modifyMIntMatrixIx ix jx f m0 =
    case readMIntMatrixIx ix jx m0 of
        (Ur x, m1) -> writeMIntMatrixIx ix jx (f x) m1
{-# INLINE modifyMIntMatrixIx #-}

-- | Zero-copy safe freeze: consumes the unique 'MIntMatrix' and returns an immutable 'IntMatrix'.
freezeMIntMatrix :: forall {r :: Nat} {c :: Nat}. MIntMatrix r c %1 -> Ur (IntMatrix r c)
freezeMIntMatrix (UnsafeMkMIntMatrix r# c# mba#) =
    runRW# $ \s0 ->
        case unsafeFreezeByteArray# mba# s0 of
            (# _, ba# #) -> Ur (UnsafeMkIntMatrix r# c# ba#)
{-# INLINE freezeMIntMatrix #-}

-- | Construct an immutable unboxed @r x c@ 'IntMatrix' filled with @v@.
replicateIntMatrix :: foreach (r :: Nat) -> foreach (c :: Nat) -> Int -> IntMatrix r c
replicateIntMatrix r c v = allocMIntMatrix r c v freezeMIntMatrix

-- | Construct an immutable unboxed @r x c@ 'IntMatrix' by applying @f@ to every @(Ix r, Ix c)@.
tabulateIxIntMatrix ::
    foreach (r :: Nat) ->
    foreach (c :: Nat) ->
    (Ix r -> Ix c -> Int) ->
    IntMatrix r c
tabulateIxIntMatrix r c f =
    let !r# = natToInt# r
        !c# = natToInt# c
        !total# = r# *# c#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case fillRows dst# r# c# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix r# c# ba#
  where
    fillRows :: MutableByteArray# RealWorld -> Int# -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    fillRows dst# r# c# i# s
        | 1# <- i# <# r# =
            case fillCols dst# c# i# (i# *# c#) 0# s of
                s' -> fillRows dst# r# c# (i# +# 1#) s'
        | otherwise = s

    fillCols :: MutableByteArray# RealWorld -> Int# -> Int# -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    fillCols dst# c# i# base# j# s
        | 1# <- j# <# c# =
            case f (UnsafeMkIx i#) (UnsafeMkIx j#) of
                I# v# -> case writeIntArray# dst# (base# +# j#) v# s of
                    s' -> fillCols dst# c# i# base# (j# +# 1#) s'
        | otherwise = s

-- | Construct the @n x n@ integer identity matrix with @1@ on the diagonal and @0@ elsewhere.
identityIntMatrix :: foreach (n :: Nat) -> IntMatrix n n
identityIntMatrix n =
    let !n# = natToInt# n
        !total# = n# *# n#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case fillRow dst# n# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix n# n# ba#
  where
    fillRow :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    fillRow dst# n# i# s
        | 1# <- i# <# n# =
            case fillCol dst# n# i# (i# *# n#) 0# s of
                s' -> fillRow dst# n# (i# +# 1#) s'
        | otherwise = s

    fillCol :: MutableByteArray# RealWorld -> Int# -> Int# -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    fillCol dst# n# i# base# j# s
        | 1# <- j# <# n# =
            let !v# = case i# ==# j# of 1# -> 1#; _ -> 0#
             in case writeIntArray# dst# (base# +# j#) v# s of
                    s' -> fillCol dst# n# i# base# (j# +# 1#) s'
        | otherwise = s

-- | Map an 'Int' transformation over every entry of an 'IntMatrix'.
mapIntMatrix :: forall {r :: Nat} {c :: Nat}. (Int -> Int) -> IntMatrix r c -> IntMatrix r c
mapIntMatrix f (UnsafeMkIntMatrix r# c# src#) =
    let !total# = r# *# c#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case go dst# total# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix r# c# ba#
  where
    go :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    go dst# total# idx# s
        | 1# <- idx# <# total# =
            case f (I# (indexIntArray# src# idx#)) of
                I# v# -> case writeIntArray# dst# idx# v# s of
                    s' -> go dst# total# (idx# +# 1#) s'
        | otherwise = s

-- | Combine two equal-dimension 'IntMatrix' values elementwise without runtime dimension checks.
zipWithIntMatrix ::
    forall {r :: Nat} {c :: Nat}.
    (Int -> Int -> Int) ->
    IntMatrix r c ->
    IntMatrix r c ->
    IntMatrix r c
zipWithIntMatrix f (UnsafeMkIntMatrix r# c# a#) (UnsafeMkIntMatrix _ _ b#) =
    let !total# = r# *# c#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case go dst# total# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix r# c# ba#
  where
    go :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    go dst# total# idx# s
        | 1# <- idx# <# total# =
            case f (I# (indexIntArray# a# idx#)) (I# (indexIntArray# b# idx#)) of
                I# v# -> case writeIntArray# dst# idx# v# s of
                    s' -> go dst# total# (idx# +# 1#) s'
        | otherwise = s

-- | Elementwise unboxed addition of two equal-dimension 'IntMatrix' values.
addIntMatrix :: forall {r :: Nat} {c :: Nat}. IntMatrix r c -> IntMatrix r c -> IntMatrix r c
addIntMatrix (UnsafeMkIntMatrix r# c# a#) (UnsafeMkIntMatrix _ _ b#) =
    let !total# = r# *# c#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case go dst# total# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix r# c# ba#
  where
    go :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    go dst# total# idx# s
        | 1# <- idx# <# total# =
            case writeIntArray# dst# idx# (indexIntArray# a# idx# +# indexIntArray# b# idx#) s of
                s' -> go dst# total# (idx# +# 1#) s'
        | otherwise = s

-- | Elementwise unboxed subtraction of two equal-dimension 'IntMatrix' values.
subIntMatrix :: forall {r :: Nat} {c :: Nat}. IntMatrix r c -> IntMatrix r c -> IntMatrix r c
subIntMatrix (UnsafeMkIntMatrix r# c# a#) (UnsafeMkIntMatrix _ _ b#) =
    let !total# = r# *# c#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case go dst# total# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix r# c# ba#
  where
    go :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    go dst# total# idx# s
        | 1# <- idx# <# total# =
            case writeIntArray# dst# idx# (indexIntArray# a# idx# -# indexIntArray# b# idx#) s of
                s' -> go dst# total# (idx# +# 1#) s'
        | otherwise = s

-- | Unboxed scalar multiplication of an 'IntMatrix' by @k@.
scaleIntMatrix :: forall {r :: Nat} {c :: Nat}. Int -> IntMatrix r c -> IntMatrix r c
scaleIntMatrix (I# k#) (UnsafeMkIntMatrix r# c# src#) =
    let !total# = r# *# c#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case go dst# total# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix r# c# ba#
  where
    go :: MutableByteArray# RealWorld -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    go dst# total# idx# s
        | 1# <- idx# <# total# =
            case writeIntArray# dst# idx# (k# *# indexIntArray# src# idx#) s of
                s' -> go dst# total# (idx# +# 1#) s'
        | otherwise = s

-- | Transpose an @r x c@ unboxed 'IntMatrix' into a @c x r@ 'IntMatrix'.
transposeIntMatrix :: forall {r :: Nat} {c :: Nat}. IntMatrix r c -> IntMatrix c r
transposeIntMatrix (UnsafeMkIntMatrix r# c# src#) =
    let !total# = r# *# c#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case goRow dst# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix c# r# ba#
  where
    goRow :: MutableByteArray# RealWorld -> Int# -> State# RealWorld -> State# RealWorld
    goRow dst# i# s
        | 1# <- i# <# r# =
            case goCol dst# i# (i# *# c#) 0# s of
                s' -> goRow dst# (i# +# 1#) s'
        | otherwise = s

    goCol :: MutableByteArray# RealWorld -> Int# -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    goCol dst# i# rowBase# j# s
        | 1# <- j# <# c# =
            case writeIntArray# dst# (j# *# r# +# i#) (indexIntArray# src# (rowBase# +# j#)) s of
                s' -> goCol dst# i# rowBase# (j# +# 1#) s'
        | otherwise = s

-- | Sum the main diagonal of a statically square @n x n@ 'IntMatrix'.
traceIntMatrix :: forall {n :: Nat}. IntMatrix n n -> Int
traceIntMatrix (UnsafeMkIntMatrix n# _ ba#) = I# (go 0# 0#)
  where
    !stride# = n# +# 1#
    go :: Int# -> Int# -> Int#
    go i# acc#
        | 1# <- i# <# n# = go (i# +# 1#) (acc# +# indexIntArray# ba# (i# *# stride#))
        | otherwise = acc#

-- | Multiply an @m x n@ unboxed 'IntMatrix' by a length-@n@ 'IntArray' without bounds checks.
matVecMulInt :: forall {m :: Nat} {n :: Nat}. IntMatrix m n -> IntArray n -> IntArray m
matVecMulInt (UnsafeMkIntMatrix m# n# a#) (UnsafeMkIntArray v#) =
    runRW# $ \s0 ->
        case newByteArray# (intBytes# m#) s0 of
            (# s1, dst# #) -> case goRow dst# 0# s1 of
                s2 -> case unsafeFreezeByteArray# dst# s2 of
                    (# _, ba# #) -> UnsafeMkIntArray ba#
  where
    goRow :: MutableByteArray# RealWorld -> Int# -> State# RealWorld -> State# RealWorld
    goRow dst# i# s
        | 1# <- i# <# m# =
            case writeIntArray# dst# i# (dotRow (i# *# n#) 0# 0#) s of
                s' -> goRow dst# (i# +# 1#) s'
        | otherwise = s

    dotRow :: Int# -> Int# -> Int# -> Int#
    dotRow rowBase# j# acc#
        | 1# <- j# <# n# =
            dotRow rowBase# (j# +# 1#) (acc# +# (indexIntArray# a# (rowBase# +# j#) *# indexIntArray# v# j#))
        | otherwise = acc#

{- | Multiply an @m x k@ unboxed 'IntMatrix' by a @k x n@ 'IntMatrix' to produce
an @m x n@ 'IntMatrix' using an allocation-free unboxed 'Int#' triple loop.
-}
mulIntMatrix ::
    forall {m :: Nat} {k :: Nat} {n :: Nat}.
    IntMatrix m k ->
    IntMatrix k n ->
    IntMatrix m n
mulIntMatrix (UnsafeMkIntMatrix m# k# a#) (UnsafeMkIntMatrix _ n# b#) =
    let !total# = m# *# n#
     in runRW# $ \s0 ->
            case newByteArray# (intBytes# total#) s0 of
                (# s1, dst# #) -> case goRow dst# 0# s1 of
                    s2 -> case unsafeFreezeByteArray# dst# s2 of
                        (# _, ba# #) -> UnsafeMkIntMatrix m# n# ba#
  where
    goRow :: MutableByteArray# RealWorld -> Int# -> State# RealWorld -> State# RealWorld
    goRow dst# i# s
        | 1# <- i# <# m# =
            case goCol dst# (i# *# k#) (i# *# n#) 0# s of
                s' -> goRow dst# (i# +# 1#) s'
        | otherwise = s

    goCol :: MutableByteArray# RealWorld -> Int# -> Int# -> Int# -> State# RealWorld -> State# RealWorld
    goCol dst# aRow# cRow# j# s
        | 1# <- j# <# n# =
            case writeIntArray# dst# (cRow# +# j#) (dot aRow# j# 0# 0#) s of
                s' -> goCol dst# aRow# cRow# (j# +# 1#) s'
        | otherwise = s

    dot :: Int# -> Int# -> Int# -> Int# -> Int#
    dot aRow# j# t# acc#
        | 1# <- t# <# k# =
            dot
                aRow#
                j#
                (t# +# 1#)
                (acc# +# (indexIntArray# a# (aRow# +# t#) *# indexIntArray# b# (t# *# n# +# j#)))
        | otherwise = acc#
