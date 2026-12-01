{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}

{- | Length-indexed unboxed 'Int' arrays ('IntArray') and linear mutable
unboxed 'Int' arrays ('MIntArray') backed by 'ByteArray#' and
'MutableByteArray#', combining @-XDependentTypes@ bounds safety with
@-XLinearTypes@ in-place updates and zero-copy safe freezing.
-}
module Data.Array.Int.Dependent (
    -- * Length-indexed unboxed Int array types
    IntArray,
    MIntArray,
    Ix,
    finToIx,
    ltToIx,
    mkIntIx,
    ixToInt,

    -- * Immutable construction and indexing
    replicateIntArray,
    tabulateIntArray,
    tabulateIxIntArray,
    lengthIntArray,
    indexIntArray,
    indexIntArrayIx,
    indexIntArrayAt,

    -- * Folds and transformations
    foldlIntArray,
    sumIntArray,
    toListIntArray,
    mapIntArray,
    zipWithIntArray,
    reverseIntArray,
    updateIntArray,
    appendIntArray,
    sliceIntArray,
    takeIntArray,
    dropIntArray,
    splitAtIntArray,

    -- * Linear mutable unboxed Int array operations
    allocIntArray,
    thawIntArray,
    sizeMIntArray,
    readMIntArray,
    readMIntArrayIx,
    writeMIntArray,
    writeMIntArrayIx,
    modifyMIntArrayIx,
    swapMIntArray,
    swapMIntArrayIx,
    freezeIntArray,
    fillIntArrayWithIx,
) where

import Data.Array.Dependent.Internal (Ix, finToIx, ixToInt, ltToIx)
import Data.Array.Int.Dependent.Internal (
    IntArray,
    MIntArray,
    allocMIntArray,
    appendIntArray,
    dropIntArray,
    fillMIntArrayWithIx,
    foldlIntArray,
    freezeMIntArray,
    indexIntArray,
    indexIntArrayAt,
    indexIntArrayIx,
    lengthIntArray,
    mapIntArrayPrim,
    mkIntIx,
    modifyMIntArrayIx,
    readMIntArray,
    readMIntArrayIx,
    reverseIntArrayPrim,
    sizeMIntArray,
    sliceIntArray,
    splitAtIntArray,
    sumIntArray,
    swapMIntArrayIx,
    takeIntArray,
    thawIntArray,
    toListIntArray,
    writeMIntArray,
    writeMIntArrayIx,
    zipWithIntArrayPrim,
 )
import Data.Fin.Dependent (Fin (..))
import Data.Linear.Dependent (Ur)
import Data.Nat.Dependent (Nat (..))
import Prelude (Int)

-- | Allocate a linear mutable unboxed 'Int' array of static length @n@ initialised with @initVal@.
allocIntArray ::
    forall b.
    foreach (n :: Nat) ->
    Int ->
    (MIntArray n %1 -> Ur b) %1 ->
    b
allocIntArray = allocMIntArray
{-# INLINE allocIntArray #-}

-- | Swap two slots addressed by 'Fin n' in place inside a linear mutable 'MIntArray'.
swapMIntArray :: forall {n :: Nat}. Fin n -> Fin n -> MIntArray n %1 -> MIntArray n
swapMIntArray i j = swapMIntArrayIx (finToIx i) (finToIx j)
{-# INLINE swapMIntArray #-}

-- | Zero-copy safe freeze: consumes the unique 'MIntArray n' and yields an immutable 'IntArray n'.
freezeIntArray :: forall {n :: Nat}. MIntArray n %1 -> Ur (IntArray n)
freezeIntArray = freezeMIntArray
{-# INLINE freezeIntArray #-}

-- | Fill every slot @0 .. n-1@ of a linear mutable 'MIntArray' using an index generator.
fillIntArrayWithIx ::
    foreach (n :: Nat) ->
    (Ix n -> Int) ->
    MIntArray n %1 ->
    MIntArray n
fillIntArrayWithIx = fillMIntArrayWithIx

-- | Construct an immutable unboxed 'IntArray n' filled with @x@.
replicateIntArray :: foreach (n :: Nat) -> Int -> IntArray n
replicateIntArray n x = allocIntArray n x freezeIntArray

-- | Construct an immutable unboxed 'IntArray n' by applying @f@ to every 'Fin n'.
tabulateIntArray :: foreach (n :: Nat) -> (Fin n -> Int) -> IntArray n
tabulateIntArray n f = allocIntArray n 0 (go n f)
  where
    go :: foreach (m :: Nat) -> (Fin m -> Int) -> MIntArray m %1 -> Ur (IntArray m)
    go Zero _ marr = freezeIntArray marr
    go (Succ m) g marr = freezeIntArray (fillFin m (\i -> i) g marr)

    fillFin ::
        forall {k :: Nat}.
        foreach (m :: Nat) ->
        (Fin (Succ m) -> Fin k) ->
        (Fin k -> Int) ->
        MIntArray k %1 ->
        MIntArray k
    fillFin Zero embed g marr = writeMIntArray (embed FZ) (g (embed FZ)) marr
    fillFin (Succ m) embed g marr =
        fillFin m (\i -> embed (FS i)) g (writeMIntArray (embed FZ) (g (embed FZ)) marr)

-- | Construct an immutable unboxed 'IntArray n' by applying @f@ to every 'Ix n'.
tabulateIxIntArray :: foreach (n :: Nat) -> (Ix n -> Int) -> IntArray n
tabulateIxIntArray n f =
    allocIntArray n 0 (\marr -> freezeIntArray (fillIntArrayWithIx n f marr))

-- | Map an 'Int' transformation over an immutable 'IntArray n', preserving static length.
mapIntArray :: forall {n :: Nat}. (Int -> Int) -> IntArray n -> IntArray n
mapIntArray = mapIntArrayPrim

-- | Combine two equal-length 'IntArray's elementwise without any length check.
zipWithIntArray :: forall {n :: Nat}. (Int -> Int -> Int) -> IntArray n -> IntArray n -> IntArray n
zipWithIntArray = zipWithIntArrayPrim

-- | Reverse an immutable 'IntArray n', preserving its static length.
reverseIntArray :: forall {n :: Nat}. IntArray n -> IntArray n
reverseIntArray = reverseIntArrayPrim

-- | Return a copy of an immutable 'IntArray n' with slot @i :: Fin n@ updated to @x@.
updateIntArray :: forall {n :: Nat}. Fin n -> Int -> IntArray n -> IntArray n
updateIntArray i x arr = thawIntArray arr (\marr -> freezeIntArray (writeMIntArray i x marr))
