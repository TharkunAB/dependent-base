{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}

{- | Length-indexed immutable arrays ('Array') built on top of linear mutable
arrays with zero runtime bounds checks and zero-copy freezing.
-}
module Data.Array.Dependent (
    -- * Immutable array and verified indices
    Array,
    Ix,
    finToIx,
    ltToIx,
    mkIx,
    ixToInt,

    -- * Construction
    replicateArray,
    tabulateArray,
    tabulateIxArray,
    fromVec,
    fromVecArray,

    -- * Indexing and folds
    lengthArray,
    indexArray,
    indexArrayIx,
    indexArrayAt,
    foldlArray,
    toListArray,
    toVecArray,

    -- * Length-preserving and length-indexed transformations
    mapArray,
    zipWithArray,
    reverseArray,
    updateArray,
    appendArray,
    sliceArray,
    takeArray,
    dropArray,
    splitAtArray,

    -- * Audited equational specification laws
    ArrayIndexSpec (..),
    CertifiedArray,
    indexArraySpec,
    indexFromVec,
    indexMapArray,
    indexZipWithArray,
    indexUpdateArraySame,
    indexUpdateArrayOther,
    fromVecArrayCertified,
    replicateArrayCertified,
    tabulateArrayCertified,
) where

import Data.Array.Dependent.Internal (
    Array (..),
    Ix (..),
    MArray (..),
    allocMArray,
    appendArray,
    dropArray,
    finToIx,
    foldlArray,
    freezeMArray,
    indexArrayAt,
    indexArrayIx,
    ixToInt,
    lengthArray,
    ltToIx,
    mkIx,
    sliceArray,
    splitAtArray,
    takeArray,
    thawArray,
    toListArray,
    writeMArrayIx,
 )
import Data.Array.Mutable.Linear.Dependent (fillWithIx)
import Data.Decision (Dec (..), Not, absurd, decEq)
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..), lookupVec (..))
import GHC.Exts (
    Int#,
    RealWorld,
    State#,
    indexArray#,
    newArray#,
    runRW#,
    sizeofArray#,
    unsafeFreezeArray#,
    writeArray#,
    (+#),
    (-#),
    (<#),
 )
import Unsafe.Coerce (unsafeCoerce)
import Prelude (error)

-- | Create an immutable array of length @n@ filled with a single element.
replicateArray :: forall a. foreach (n :: Nat) -> a -> Array n a
replicateArray n x = allocMArray n x freezeMArray
{-# INLINE replicateArray #-}

-- | Create an immutable array of length @n@ from a total index generator @Ix n -> a@.
tabulateIxArray :: forall a. foreach (n :: Nat) -> (Ix n -> a) -> Array n a
tabulateIxArray n f =
    allocMArray
        n
        (error "Data.Array.Dependent.tabulateIxArray: uninitialized slot")
        (\marr -> freezeMArray (fillWithIx n f marr))

-- | Create an immutable array of length @n@ from a 'Fin n' generator.
tabulateArray :: forall a. foreach (n :: Nat) -> (Fin n -> a) -> Array n a
tabulateArray n f =
    allocMArray
        n
        (error "Data.Array.Dependent.tabulateArray: uninitialized slot")
        (\marr -> freezeMArray (fillFin n 0# f marr))
  where
    fillFin ::
        forall {k :: Nat}.
        foreach (m :: Nat) ->
        Int# ->
        (Fin m -> a) ->
        MArray k a %1 ->
        MArray k a
    fillFin Zero _ _ marr = marr
    fillFin (Succ m') i# g marr =
        fillFin m' (i# +# 1#) (\j -> g (FS j)) (writeMArrayIx (UnsafeMkIx i#) (g FZ) marr)

-- | Total bounds-checked indexing of an immutable array using 'Fin n'.
indexArray :: forall {n :: Nat} {a}. Fin n -> Array n a -> a
indexArray i arr = indexArrayIx (finToIx i) arr
{-# INLINE indexArray #-}

-- | Convert a length-indexed vector 'Vec a n' to an 'Array n a' without an explicit length argument.
fromVec :: forall {n :: Nat} {a}. Vec a n -> Array n a
fromVec vec =
    runRW#
        ( \s0 ->
            let !len# = vecLen# 0# vec
             in case newArray# len# (error "Data.Array.Dependent.fromVec: uninitialized slot") s0 of
                    (# s1, marr# #) ->
                        let fill :: forall {m :: Nat}. Int# -> Vec a m -> State# RealWorld -> Array n a
                            fill _ VNil s = case unsafeFreezeArray# marr# s of
                                (# _, arr# #) -> UnsafeMkArray arr#
                            fill i# (VCons x xs) s = case writeArray# marr# i# x s of
                                s' -> fill (i# +# 1#) xs s'
                         in fill 0# vec s1
        )
  where
    vecLen# :: forall {m :: Nat}. Int# -> Vec a m -> Int#
    vecLen# acc VNil = acc
    vecLen# acc (VCons _ xs) = vecLen# (acc +# 1#) xs

-- | Convert a length-indexed vector 'Vec a n' to an 'Array n a' in one linear pass.
fromVecArray :: forall a. foreach (n :: Nat) -> Vec a n -> Array n a
fromVecArray n vec =
    allocMArray
        n
        (error "Data.Array.Dependent.fromVecArray: uninitialized slot")
        (\marr -> freezeMArray (go 0# vec marr))
  where
    go :: forall {k :: Nat} {m :: Nat}. Int# -> Vec a m -> MArray k a %1 -> MArray k a
    go _ VNil marr = marr
    go i# (VCons x xs) marr = go (i# +# 1#) xs (writeMArrayIx (UnsafeMkIx i#) x marr)

-- | Convert an 'Array n a' to a length-indexed vector 'Vec a n'.
toVecArray :: forall a. foreach (n :: Nat) -> Array n a -> Vec a n
toVecArray n (UnsafeMkArray arr#) = go n 0#
  where
    go :: foreach (m :: Nat) -> Int# -> Vec a m
    go Zero _ = VNil
    go (Succ m') i# =
        case indexArray# arr# i# of
            (# x #) -> VCons x (go m' (i# +# 1#))

-- | Map a function over an array while preserving its static length @n@.
mapArray :: forall {n :: Nat} {a} {b}. (a -> b) -> Array n a -> Array n b
mapArray f (UnsafeMkArray src#) =
    runRW#
        ( \s0 ->
            let len# = sizeofArray# src#
             in case newArray# len# (error "Data.Array.Dependent.mapArray: uninitialized slot") s0 of
                    (# s1, dst# #) ->
                        let go i# s =
                                case i# <# len# of
                                    1# -> case indexArray# src# i# of
                                        (# x #) -> case writeArray# dst# i# (f x) s of
                                            s' -> go (i# +# 1#) s'
                                    _ -> case unsafeFreezeArray# dst# s of
                                        (# _, res# #) -> UnsafeMkArray res#
                         in go 0# s1
        )

-- | Combine two equal-length arrays elementwise; length equality is enforced statically.
zipWithArray ::
    forall {n :: Nat} {a} {b} {c}.
    (a -> b -> c) ->
    Array n a ->
    Array n b ->
    Array n c
zipWithArray f (UnsafeMkArray xs#) (UnsafeMkArray ys#) =
    runRW#
        ( \s0 ->
            let len# = sizeofArray# xs#
             in case newArray# len# (error "Data.Array.Dependent.zipWithArray: uninitialized slot") s0 of
                    (# s1, dst# #) ->
                        let go i# s =
                                case i# <# len# of
                                    1# -> case indexArray# xs# i# of
                                        (# x #) -> case indexArray# ys# i# of
                                            (# y #) -> case writeArray# dst# i# (f x y) s of
                                                s' -> go (i# +# 1#) s'
                                    _ -> case unsafeFreezeArray# dst# s of
                                        (# _, res# #) -> UnsafeMkArray res#
                         in go 0# s1
        )

-- | Reverse an array while preserving its static length @n@.
reverseArray :: forall {n :: Nat} {a}. Array n a -> Array n a
reverseArray (UnsafeMkArray src#) =
    runRW#
        ( \s0 ->
            let len# = sizeofArray# src#
             in case newArray# len# (error "Data.Array.Dependent.reverseArray: uninitialized slot") s0 of
                    (# s1, dst# #) ->
                        let go i# s =
                                case i# <# len# of
                                    1# -> case indexArray# src# ((len# -# 1#) -# i#) of
                                        (# x #) -> case writeArray# dst# i# x s of
                                            s' -> go (i# +# 1#) s'
                                    _ -> case unsafeFreezeArray# dst# s of
                                        (# _, res# #) -> UnsafeMkArray res#
                         in go 0# s1
        )

-- | Functional single-slot update of an immutable array via linear 'Data.Array.Mutable.Linear.Dependent.thaw' and zero-copy 'Data.Array.Mutable.Linear.Dependent.freeze'.
updateArray :: forall {n :: Nat} {a}. Fin n -> a -> Array n a -> Array n a
updateArray i val arr =
    thawArray arr (\marr -> freezeMArray (writeMArrayIx (finToIx i) val marr))
{-# INLINE updateArray #-}

{- Note [Audited equational array laws]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Immutable 'Array' operations wrap GHC's unboxed 'Array#' primops ('newArray#',
'writeArray#', 'indexArray#', 'unsafeFreezeArray#', 'thawArray#'), which are
opaque at the type level and cannot reduce by source equations.

The specification laws below extend the audited trusted kernel of
"Data.Array.Dependent.Internal" (see Note [Trusted linear-dependent array boundary]
in "Data.Array.Dependent.Internal") with propositional equalities connecting
'indexArray' to 'fromVec', 'mapArray', 'zipWithArray', and 'updateArray', as
well as certified builders ('fromVecArrayCertified', 'replicateArrayCertified',
'tabulateArrayCertified') that pair each constructed array with its universal
indexing equation.

Each law forces its structural runtime arguments (the length @n@, index @i@,
and array/vector spine where relevant), and 'indexUpdateArrayOther' checks
@decEq i j@ before casting 'Refl', so a divergent or contradictory premise
cannot produce a false equality witness.
-}

forceNat :: Nat -> ()
forceNat Zero = ()
forceNat (Succ n) = forceNat n

forceFin :: forall {n :: Nat}. Fin n -> ()
forceFin FZ = ()
forceFin (FS i) = forceFin i

forceVecSpine :: forall {a} {n :: Nat}. Vec a n -> ()
forceVecSpine VNil = ()
forceVecSpine (VCons _ xs) = forceVecSpine xs

forceArray :: forall {n :: Nat} {a}. Array n a -> ()
forceArray (UnsafeMkArray _) = ()

{- | Audited equational law: indexing an array built with 'fromVec' agrees with
'lookupVec'. See Note [Audited equational array laws].
-}
indexFromVec ::
    forall {n :: Nat} {a}.
    foreach (i :: Fin n) ->
    foreach (v :: Vec a n) ->
    indexArray i (fromVec v) :~: lookupVec i v
indexFromVec i v =
    case (forceFin i, forceVecSpine v) of
        ((), ()) -> unsafeCoerce (Refl :: a :~: a)

{- | Audited equational law: indexing a mapped array applies @f@ to the indexed
element. See Note [Audited equational array laws].
-}
indexMapArray ::
    forall {n :: Nat} {a} {b}.
    foreach (f :: a -> b) ->
    foreach (i :: Fin n) ->
    foreach (arr :: Array n a) ->
    indexArray i (mapArray f arr) :~: f (indexArray i arr)
indexMapArray _ i arr =
    case (forceFin i, forceArray arr) of
        ((), ()) -> unsafeCoerce (Refl :: b :~: b)

{- | Audited equational law: indexing a zipped array combines the indexed
elements with @f@. See Note [Audited equational array laws].
-}
indexZipWithArray ::
    forall {n :: Nat} {a} {b} {c}.
    foreach (f :: a -> b -> c) ->
    foreach (i :: Fin n) ->
    foreach (xs :: Array n a) ->
    foreach (ys :: Array n b) ->
    indexArray i (zipWithArray f xs ys) :~: f (indexArray i xs) (indexArray i ys)
indexZipWithArray _ i xs ys =
    case (forceFin i, forceArray xs, forceArray ys) of
        ((), (), ()) -> unsafeCoerce (Refl :: c :~: c)

{- | Audited equational law: indexing at the updated slot returns the written
value. See Note [Audited equational array laws].
-}
indexUpdateArraySame ::
    forall {n :: Nat} {a}.
    foreach (i :: Fin n) ->
    foreach (x :: a) ->
    foreach (arr :: Array n a) ->
    indexArray i (updateArray i x arr) :~: x
indexUpdateArraySame i _ arr =
    case (forceFin i, forceArray arr) of
        ((), ()) -> unsafeCoerce (Refl :: a :~: a)

{- | Audited equational law: updating slot @j@ leaves slot @i@ unchanged when
@i@ and @j@ are distinct. See Note [Audited equational array laws].
-}
indexUpdateArrayOther ::
    forall {n :: Nat} {a}.
    foreach (i :: Fin n) ->
    foreach (j :: Fin n) ->
    Not (i :~: j) ->
    foreach (x :: a) ->
    foreach (arr :: Array n a) ->
    indexArray i (updateArray j x arr) :~: indexArray i arr
indexUpdateArrayOther i j neq _ arr =
    case forceArray arr of
        () -> case decEq i j of
            Yes Refl -> absurd (neq Refl)
            No _ -> unsafeCoerce (Refl :: a :~: a)

-- | Proof witness that every element @indexArray i arr@ equals @spec i@.
type ArrayIndexSpec ::
    forall {ms :: Matchability}.
    forall (n :: Nat) (a :: Type) ->
    (Fin n %ms -> a) ->
    Array n a ->
    Type
data ArrayIndexSpec n a spec arr where
    MkArrayIndexSpec ::
        forall {ms :: Matchability} {n :: Nat} {a} {spec :: Fin n %ms -> a} {arr :: Array n a}.
        (foreach (i :: Fin n) -> indexArray i arr :~: spec i) ->
        ArrayIndexSpec n a spec arr

-- | An immutable array paired with its equational elementwise specification.
type CertifiedArray ::
    forall {ms :: Matchability}.
    forall (n :: Nat) (a :: Type) ->
    (Fin n %ms -> a) ->
    Type
type CertifiedArray n a spec =
    some (arr :: Array n a) | ArrayIndexSpec n a spec arr

-- | Eliminate an 'ArrayIndexSpec' witness at a concrete index @i@.
indexArraySpec ::
    forall {ms :: Matchability} {n :: Nat} {a} {spec :: Fin n %ms -> a} {arr :: Array n a}.
    ArrayIndexSpec n a spec arr ->
    foreach (i :: Fin n) ->
    indexArray i arr :~: spec i
indexArraySpec (MkArrayIndexSpec proof) i = proof i

{- | Convert a 'Vec a n' to an 'Array n a' paired with its audited equational
indexing law @indexArray i arr :~: lookupVec i v@.
See Note [Audited equational array laws].
-}
fromVecArrayCertified ::
    forall a.
    foreach (n :: Nat) ->
    foreach (v :: Vec a n) ->
    CertifiedArray n a (\i -> lookupVec i v)
fromVecArrayCertified n v =
    case (forceNat n, forceVecSpine v) of
        ((), ()) ->
            case fromVecArray n v of
                arr ->
                    Pair
                        arr
                        (MkArrayIndexSpec (\i -> case forceFin i of () -> unsafeCoerce (Refl :: a :~: a)))

{- | Build a constant array of length @n@ paired with its audited equational
indexing law @indexArray i arr :~: x@.
See Note [Audited equational array laws].
-}
replicateArrayCertified ::
    forall a.
    foreach (n :: Nat) ->
    foreach (x :: a) ->
    CertifiedArray n a (\_ -> x)
replicateArrayCertified n x =
    case forceNat n of
        () ->
            case replicateArray n x of
                arr ->
                    Pair
                        arr
                        (MkArrayIndexSpec (\i -> case forceFin i of () -> unsafeCoerce (Refl :: a :~: a)))

{- | Build a tabulated array of length @n@ from an indexed evaluator for
@f :: Fin n %mf -> a@, paired with its audited equational indexing law
@indexArray i arr :~: f i@.
See Note [Audited equational array laws].
-}
tabulateArrayCertified ::
    forall a {mf :: Matchability}.
    foreach (n :: Nat) ->
    forall (f :: Fin n %mf -> a) ->
    (foreach (i :: Fin n) -> Inspect (f i)) ->
    CertifiedArray n a f
tabulateArrayCertified n _ evalF =
    case forceNat n of
        () ->
            case tabulateArray n (\i -> case evalF i of Reveal x Refl -> x) of
                arr ->
                    Pair
                        arr
                        (MkArrayIndexSpec (\i -> case forceFin i of () -> unsafeCoerce (Refl :: a :~: a)))
