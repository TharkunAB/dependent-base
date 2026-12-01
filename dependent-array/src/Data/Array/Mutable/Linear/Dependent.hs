{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}

{- | Safe linear mutable array API ('MArray') combining type-level length
indexing with linear ownership for unchecked in-place updates and zero-copy
safe 'freeze'.
-}
module Data.Array.Mutable.Linear.Dependent (
    -- * Linear mutable array and verified indices
    MArray,
    Ix,
    finToIx,
    ltToIx,
    ixToInt,

    -- * Allocation, mutation, and zero-copy freeze
    allocArray,
    thaw,
    size,
    read,
    readIx,
    write,
    writeIx,
    modifyIx,
    swap,
    swapIx,
    freeze,
    fillWithIx,
) where

import Data.Array.Dependent.Internal (
    Array,
    Ix (..),
    MArray,
    allocMArray,
    finToIx,
    freezeMArray,
    ixToInt,
    ltToIx,
    modifyMArrayIx,
    natToInt#,
    readMArray,
    readMArrayIx,
    sizeMArray,
    swapMArrayIx,
    thawArray,
    writeMArray,
    writeMArrayIx,
 )
import Data.Fin.Dependent (Fin)
import Data.Linear.Dependent (LPair, Ur)
import Data.Nat.Dependent (Nat)
import GHC.Exts (Int#, (+#), (<#))
import Prelude (Int)

-- | Allocate a linear mutable array of static length @n@ initialized with @initVal@.
allocArray ::
    forall a b.
    foreach (n :: Nat) ->
    a ->
    (MArray n a %1 -> Ur b) %1 ->
    b
allocArray = allocMArray
{-# INLINE allocArray #-}

-- | Copy an immutable 'Array n a' into a fresh linear 'MArray n a'.
thaw ::
    forall {n :: Nat} {a} {b}.
    Array n a ->
    (MArray n a %1 -> Ur b) %1 ->
    b
thaw = thawArray
{-# INLINE thaw #-}

-- | Query the length of a linear mutable array in O(1).
size :: forall {n :: Nat} {a}. MArray n a %1 -> LPair (Ur Int) (MArray n a)
size = sizeMArray
{-# INLINE size #-}

-- | Read slot @i :: Fin n@ with zero runtime bounds checks.
read :: forall {n :: Nat} {a}. Fin n -> MArray n a %1 -> LPair (Ur a) (MArray n a)
read = readMArray
{-# INLINE read #-}

-- | Read slot @i :: Ix n@ with zero runtime bounds checks.
readIx :: forall {n :: Nat} {a}. Ix n -> MArray n a %1 -> LPair (Ur a) (MArray n a)
readIx = readMArrayIx
{-# INLINE readIx #-}

-- | Write slot @i :: Fin n@ in place with zero runtime bounds checks.
write :: forall {n :: Nat} {a}. Fin n -> a -> MArray n a %1 -> MArray n a
write = writeMArray
{-# INLINE write #-}

-- | Write slot @i :: Ix n@ in place with zero runtime bounds checks.
writeIx :: forall {n :: Nat} {a}. Ix n -> a -> MArray n a %1 -> MArray n a
writeIx = writeMArrayIx
{-# INLINE writeIx #-}

-- | Update slot @i :: Ix n@ in place with a pure function.
modifyIx :: forall {n :: Nat} {a}. Ix n -> (a -> a) -> MArray n a %1 -> MArray n a
modifyIx = modifyMArrayIx
{-# INLINE modifyIx #-}

-- | Swap two slots addressed by 'Fin n' in place.
swap :: forall {n :: Nat} {a}. Fin n -> Fin n -> MArray n a %1 -> MArray n a
swap i j = swapMArrayIx (finToIx i) (finToIx j)
{-# INLINE swap #-}

-- | Swap two slots addressed by 'Ix n' in place.
swapIx :: forall {n :: Nat} {a}. Ix n -> Ix n -> MArray n a %1 -> MArray n a
swapIx = swapMArrayIx
{-# INLINE swapIx #-}

-- | Zero-copy safe freeze: consumes the unique 'MArray n a' and yields an immutable 'Array n a'.
freeze :: forall {n :: Nat} {a}. MArray n a %1 -> Ur (Array n a)
freeze = freezeMArray
{-# INLINE freeze #-}

-- | Fill every slot @0 .. n-1@ of a linear mutable array using an index generator.
fillWithIx ::
    forall a.
    foreach (n :: Nat) ->
    (Ix n -> a) ->
    MArray n a %1 ->
    MArray n a
fillWithIx n f = go 0#
  where
    len# :: Int#
    len# = natToInt# n
    go :: Int# -> MArray n a %1 -> MArray n a
    go i# marr =
        case i# <# len# of
            1# -> go (i# +# 1#) (writeMArrayIx (UnsafeMkIx i#) (f (UnsafeMkIx i#)) marr)
            _ -> marr
