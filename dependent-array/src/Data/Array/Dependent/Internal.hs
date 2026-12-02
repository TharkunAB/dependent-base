{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Trusted primop core for length-indexed immutable arrays ('Array') and
linear mutable arrays ('MArray') with zero runtime bounds checks and zero-copy
safe freezing.
-}
module Data.Array.Dependent.Internal (
    -- * Length-indexed types and machine indices
    Array (..),
    MArray (..),
    Ix (..),
    natToInt#,
    finToInt#,
    finToIx,
    ltToIx,
    mkIx,
    ixToInt,

    -- * Immutable array primitives
    lengthArray,
    indexArrayIx,
    indexArray,
    indexArrayAt,
    foldlArray,
    toListArray,
    appendArray,
    sliceArray,
    takeArray,
    dropArray,
    splitAtArray,

    -- * Linear mutable array primitives
    allocMArray,
    thawArray,
    sizeMArray,
    readMArrayIx,
    readMArray,
    writeMArrayIx,
    writeMArray,
    modifyMArrayIx,
    swapMArrayIx,
    freezeMArray,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (LE, LTNat, Nat (..), plus)
import GHC.Exts (
    Array#,
    Int (..),
    Int#,
    MutableArray#,
    RealWorld,
    State#,
    cloneArray#,
    copyArray#,
    indexArray#,
    newArray#,
    readArray#,
    runRW#,
    sizeofArray#,
    sizeofMutableArray#,
    thawArray#,
    unsafeFreezeArray#,
    writeArray#,
    (+#),
    (-#),
    (<#),
    (>=#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Maybe (..), error)

{- Note [Trusted linear-dependent array boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This internal module forms the small audited boundary connecting GHC's
unboxed array primops to Dependent Haskell length indices and Linear Haskell
unique ownership:

1. Length invariant: every @Array n a@ wraps an @Array# a@ whose
   @sizeofArray#@ equals @natToInt# n@, and every @MArray n a@ wraps a
   @MutableArray# RealWorld a@ whose @sizeofMutableArray#@ equals
   @natToInt# n@.
2. Index invariant: every @Ix n@ wraps an unboxed @Int#@ satisfying
   @0# <=# i# <# natToInt# n@, constructed only from @Fin n@, @LTNat i n@, or
   a single boundary check against @sizeofArray#@. All reads and writes using
   @Ix n@ or @Fin n@ therefore omit runtime bounds checks safely.
3. Role safety: 'Array', 'MArray', and 'Ix' assign nominal role to their
   length/bound index @n :: Nat@ so @Data.Coerce.coerce@ cannot change array
   bounds or forge out-of-bounds indices.
4. Linearity and zero-copy freeze: @allocMArray@ and @thawArray@ hand the
   caller the sole linear handle @MArray n a@. Every linear mutation consumes
   the incoming @MArray n a@ strictly via pattern matching before sequencing
   the next primop through @runRW#@, preserving evaluation order at @-O2@.
   @freezeMArray :: MArray n a %1 -> Ur (Array n a)@ consumes the unique
   mutable handle and calls @unsafeFreezeArray#@ with zero copying.
-}

-- | Immutable array whose static length is @n :: Nat@.
type role Array nominal representational
data Array (n :: Nat) (a :: Type) = UnsafeMkArray (Array# a)

-- | Linearly owned mutable array whose static length is @n :: Nat@.
type role MArray nominal nominal
data MArray (n :: Nat) (a :: Type) where
    UnsafeMkMArray :: MutableArray# RealWorld a -> MArray n a

-- | Machine-word index guaranteed to satisfy @0 <= i < n@.
type role Ix nominal
data Ix (n :: Nat) = UnsafeMkIx Int#

-- | Linear wrapper around GHC's 'runRW#' for trusted primop sequencing.
unsafeRunRWLinear :: forall o. (State# RealWorld -> o) %1 -> o
unsafeRunRWLinear = unsafeCoerce (runRW# @_ @o)
{-# INLINE unsafeRunRWLinear #-}

-- | Convert a Peano 'Nat' to an unboxed machine 'Int#'.
natToInt# :: Nat -> Int#
natToInt# = go 0#
  where
    go :: Int# -> Nat -> Int#
    go acc Zero = acc
    go acc (Succ n) = go (acc +# 1#) n

-- | Convert a bounded 'Fin n' index to an unboxed machine 'Int#'.
finToInt# :: forall {n :: Nat}. Fin n -> Int#
finToInt# = go 0#
  where
    go :: forall {m :: Nat}. Int# -> Fin m -> Int#
    go acc FZ = acc
    go acc (FS i) = go (acc +# 1#) i

-- | Convert a 'Fin n' proof into an O(1)-width machine index 'Ix n'.
finToIx :: forall {n :: Nat}. Fin n -> Ix n
finToIx i = UnsafeMkIx (finToInt# i)
{-# INLINE finToIx #-}

-- | Convert an explicit index @i@ with proof @LTNat i n@ into an 'Ix n'.
ltToIx :: forall {n :: Nat}. foreach (i :: Nat) -> LTNat i n -> Ix n
ltToIx i _ = UnsafeMkIx (natToInt# i)
{-# INLINE ltToIx #-}

-- | Check a runtime 'Int' once against an array's length to obtain an 'Ix n'.
mkIx :: forall {n :: Nat} {a}. Int -> Array n a -> Maybe (Ix n)
mkIx (I# i#) (UnsafeMkArray arr#) =
    case (i# >=# 0#) of
        1# -> case (i# <# sizeofArray# arr#) of
            1# -> Just (UnsafeMkIx i#)
            _ -> Nothing
        _ -> Nothing
{-# INLINE mkIx #-}

-- | Convert an 'Ix n' to a boxed 'Int'.
ixToInt :: forall {n :: Nat}. Ix n -> Int
ixToInt (UnsafeMkIx i#) = I# i#
{-# INLINE ixToInt #-}

-- | Read the length of an immutable array in O(1).
lengthArray :: forall {n :: Nat} {a}. Array n a -> Int
lengthArray (UnsafeMkArray arr#) = I# (sizeofArray# arr#)
{-# INLINE lengthArray #-}

-- | Index an immutable array with a verified machine index 'Ix n' (zero bounds check).
indexArrayIx :: forall {n :: Nat} {a}. Ix n -> Array n a -> a
indexArrayIx (UnsafeMkIx i#) (UnsafeMkArray arr#) =
    case indexArray# arr# i# of
        (# x #) -> x
{-# INLINE indexArrayIx #-}

-- | Total bounds-checked indexing of an immutable array using 'Fin n'.
indexArray :: forall {n :: Nat} {a}. Fin n -> Array n a -> a
indexArray i arr = indexArrayIx (finToIx i) arr
{-# INLINE indexArray #-}

-- | Total bounds-checked indexing of an immutable array using @LTNat i n@.
indexArrayAt :: forall {n :: Nat} {a}. foreach (i :: Nat) -> LTNat i n -> Array n a -> a
indexArrayAt i pf arr = indexArrayIx (ltToIx i pf) arr
{-# INLINE indexArrayAt #-}

-- | Strict left fold over an immutable array using an unboxed 'Int#' loop.
foldlArray :: forall {n :: Nat} {a} {b}. (b -> a -> b) -> b -> Array n a -> b
foldlArray f z0 (UnsafeMkArray arr#) = go 0# z0
  where
    len# = sizeofArray# arr#
    go i# !acc =
        case i# <# len# of
            1# -> case indexArray# arr# i# of
                (# x #) -> go (i# +# 1#) (f acc x)
            _ -> acc
{-# INLINE foldlArray #-}

-- | Convert an immutable array to a list in index order.
toListArray :: forall {n :: Nat} {a}. Array n a -> [a]
toListArray (UnsafeMkArray arr#) = go 0#
  where
    len# = sizeofArray# arr#
    go i# =
        case i# <# len# of
            1# -> case indexArray# arr# i# of
                (# x #) -> x : go (i# +# 1#)
            _ -> []
{-# INLINE toListArray #-}

{- | Concatenate two length-indexed immutable arrays using bulk 'copyArray#'
and zero-copy 'unsafeFreezeArray#' with zero runtime bounds checks.
-}
appendArray :: forall {m :: Nat} {n :: Nat} {a}. Array m a -> Array n a -> Array (plus m n) a
appendArray (UnsafeMkArray a1#) (UnsafeMkArray a2#) =
    runRW#
        ( \s0 ->
            let !len1# = sizeofArray# a1#
                !len2# = sizeofArray# a2#
             in case newArray# (len1# +# len2#) (error "Data.Array.Dependent.appendArray: uninitialized slot") s0 of
                    (# s1, dst# #) -> case copyArray# a1# 0# dst# 0# len1# s1 of
                        s2 -> case copyArray# a2# 0# dst# len1# len2# s2 of
                            s3 -> case unsafeFreezeArray# dst# s3 of
                                (# _, res# #) -> UnsafeMkArray res#
        )
{-# INLINE appendArray #-}

{- | Extract a verified slice of length @len@ starting at offset @off@ via a
single 'cloneArray#' primop with zero runtime bounds checks.
-}
sliceArray ::
    forall {n :: Nat} {a}.
    foreach (off :: Nat) ->
    foreach (len :: Nat) ->
    LE (plus off len) n ->
    Array n a ->
    Array len a
sliceArray off len _ (UnsafeMkArray src#) =
    UnsafeMkArray (cloneArray# src# (natToInt# off) (natToInt# len))
{-# INLINE sliceArray #-}

-- | Take the first @m@ elements of an @Array (plus m n) a@ via 'cloneArray#'.
takeArray :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Array (plus m n) a -> Array m a
takeArray m (UnsafeMkArray src#) =
    UnsafeMkArray (cloneArray# src# 0# (natToInt# m))
{-# INLINE takeArray #-}

-- | Drop the first @m@ elements of an @Array (plus m n) a@ via 'cloneArray#'.
dropArray :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Array (plus m n) a -> Array n a
dropArray m (UnsafeMkArray src#) =
    let !off# = natToInt# m
        !len# = sizeofArray# src# -# off#
     in UnsafeMkArray (cloneArray# src# off# len#)
{-# INLINE dropArray #-}

-- | Split an @Array (plus m n) a@ at offset @m@ into two cloned sub-arrays.
splitAtArray :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Array (plus m n) a -> (Array m a, Array n a)
splitAtArray m (UnsafeMkArray src#) =
    let !off# = natToInt# m
        !rem# = sizeofArray# src# -# off#
     in (UnsafeMkArray (cloneArray# src# 0# off#), UnsafeMkArray (cloneArray# src# off# rem#))
{-# INLINE splitAtArray #-}

-- | Allocate a linear mutable array of static length @n@, run a linear scope, and return its result.
allocMArray ::
    forall a b.
    foreach (n :: Nat) ->
    a ->
    (MArray n a %1 -> Ur b) %1 ->
    b
allocMArray n initVal k =
    case unsafeRunRWLinear
        ( \s0 -> case newArray# (natToInt# n) initVal s0 of
            (# _, marr# #) -> k (UnsafeMkMArray marr#)
        ) of
        Ur res -> res
{-# INLINE allocMArray #-}

-- | Copy an immutable array into a fresh linear mutable array for in-place updates.
thawArray ::
    forall {n :: Nat} {a} {b}.
    Array n a ->
    (MArray n a %1 -> Ur b) %1 ->
    b
thawArray (UnsafeMkArray arr#) k =
    case unsafeRunRWLinear
        ( \s0 -> case thawArray# arr# 0# (sizeofArray# arr#) s0 of
            (# _, marr# #) -> k (UnsafeMkMArray marr#)
        ) of
        Ur res -> res
{-# INLINE thawArray #-}

-- | Read the length of a linear mutable array in O(1) while returning its handle.
sizeMArray :: forall {n :: Nat} {a}. MArray n a %1 -> (Ur Int, MArray n a)
sizeMArray (UnsafeMkMArray marr#) =
    (Ur (I# (sizeofMutableArray# marr#)), UnsafeMkMArray marr#)
{-# INLINE sizeMArray #-}

-- | Read slot @i@ of a linear mutable array with zero bounds checks.
readMArrayIx :: forall {n :: Nat} {a}. Ix n -> MArray n a %1 -> (Ur a, MArray n a)
readMArrayIx (UnsafeMkIx i#) (UnsafeMkMArray marr#) =
    unsafeRunRWLinear
        ( \s -> case readArray# marr# i# s of
            (# _, x #) -> (Ur x, UnsafeMkMArray marr#)
        )
{-# INLINE readMArrayIx #-}

-- | Read slot @i :: Fin n@ of a linear mutable array with zero bounds checks.
readMArray :: forall {n :: Nat} {a}. Fin n -> MArray n a %1 -> (Ur a, MArray n a)
readMArray i marr = readMArrayIx (finToIx i) marr
{-# INLINE readMArray #-}

-- | Write slot @i@ of a linear mutable array in place with zero bounds checks.
writeMArrayIx :: forall {n :: Nat} {a}. Ix n -> a -> MArray n a %1 -> MArray n a
writeMArrayIx (UnsafeMkIx i#) x (UnsafeMkMArray marr#) =
    unsafeRunRWLinear
        ( \s -> case writeArray# marr# i# x s of
            _ -> UnsafeMkMArray marr#
        )
{-# INLINE writeMArrayIx #-}

-- | Write slot @i :: Fin n@ of a linear mutable array in place with zero bounds checks.
writeMArray :: forall {n :: Nat} {a}. Fin n -> a -> MArray n a %1 -> MArray n a
writeMArray i x marr = writeMArrayIx (finToIx i) x marr
{-# INLINE writeMArray #-}

-- | Apply a pure function in place to slot @i@ of a linear mutable array.
modifyMArrayIx :: forall {n :: Nat} {a}. Ix n -> (a -> a) -> MArray n a %1 -> MArray n a
modifyMArrayIx i f marr =
    case readMArrayIx i marr of
        (Ur x, marr') -> writeMArrayIx i (f x) marr'
{-# INLINE modifyMArrayIx #-}

-- | Swap slots @i@ and @j@ in place inside a linear mutable array with zero bounds checks.
swapMArrayIx :: forall {n :: Nat} {a}. Ix n -> Ix n -> MArray n a %1 -> MArray n a
swapMArrayIx i j marr =
    case readMArrayIx i marr of
        (Ur xi, marr1) ->
            case readMArrayIx j marr1 of
                (Ur xj, marr2) ->
                    writeMArrayIx j xi (writeMArrayIx i xj marr2)
{-# INLINE swapMArrayIx #-}

{- | Consume a linearly owned mutable array and freeze it in O(1) without copying
elements, producing an immutable 'Array n a' of the same static length @n@.
-}
freezeMArray :: forall {n :: Nat} {a}. MArray n a %1 -> Ur (Array n a)
freezeMArray (UnsafeMkMArray marr#) =
    unsafeRunRWLinear
        ( \s -> case unsafeFreezeArray# marr# s of
            (# _, arr# #) -> Ur (UnsafeMkArray arr#)
        )
{-# INLINE freezeMArray #-}
