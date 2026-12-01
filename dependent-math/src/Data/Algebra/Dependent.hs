{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Verified algebraic structures, first-class @foreach@ bundles, homomorphisms,
canonical instances, and generic algebraic theorems.
-}
module Data.Algebra.Dependent (
    -- * Algebraic law types
    Associative,
    Commutative,
    LeftIdentity,
    RightIdentity,
    LeftZero,
    RightZero,
    LeftDistributive,
    RightDistributive,
    Involutive,
    Idempotent,

    -- * Parameterized algebraic structures
    IsSemigroup (..),
    IsMonoid (..),
    IsCommutativeMonoid (..),
    IsSemiring (..),
    IsCommutativeSemiring (..),

    -- * First-class bundles
    SemigroupBundle (..),
    MonoidBundle (..),
    CommutativeMonoidBundle (..),
    SemiringBundle (..),

    -- * Verified homomorphisms
    SemigroupHom (..),
    MonoidHom (..),
    SemiringHom (..),
    monoidHomId,
    monoidHomComp,
    sizeMonoidHom,

    -- * Certified helper operations
    appendOrdering (..),
    foldrOp (..),

    -- * Canonical instances
    natPlusIsSemigroup,
    natPlusIsMonoid,
    natPlusIsCommMonoid,
    natPlusSemigroup,
    natPlusMonoid,
    natPlusCommMonoid,
    natMulIsSemigroup,
    natMulIsMonoid,
    natMulIsCommMonoid,
    natMulSemigroup,
    natMulMonoid,
    natMulCommMonoid,
    natIsSemiring,
    natSemiring,
    boolAndCommMonoid,
    boolOrCommMonoid,
    boolSemiring,
    listAppendMonoid,
    nonEmptyAppendSemigroup,
    orderingMonoid,

    -- * Generic theorems
    monoidUnitUnique,
    commSwapMiddle,
    foldrOpAppend,
) where

import Data.Algebra.Dependent.Internal (appendOrdering (..), foldrOp (..))
import Data.Bool.Dependent (
    Bool (..),
    andAssoc,
    andComm,
    andFalseR,
    andTrueL,
    andTrueR,
    orAssoc,
    orComm,
    orFalseL,
    orFalseR,
    (&&) (..),
    (||) (..),
 )
import Data.Function.Dependent (id (..), (.))
import Data.Kind (Type)
import Data.List.Dependent (size (..), (++) (..))
import Data.List.Dependent.Properties (appendAssoc, appendNilR, lengthAppend)
import Data.List.NonEmpty.Dependent (NonEmpty, appendAssocNE, appendNE (..))
import Data.Nat.Dependent (Nat (..), mul (..), plus (..))
import Data.Nat.Dependent.Properties (
    mulAssoc,
    mulComm,
    mulDistribL,
    mulDistribR,
    mulOneL,
    mulOneR,
    mulZero,
    plusAssoc,
    plusComm,
    plusZero,
 )
import Data.Ord.Dependent (Ordering (..))
import Data.Type.Equality.Dependent (Inspect (..), U, cong, sym, trans, (:~:) (Refl))
import Prelude ()

{- Note [Explicit foreach algebraic bundles]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Class methods whose dictionary comes from a constraint do not yet reduce in
types (known limitation L5). Parameterizing law records ('IsSemigroup',
'IsMonoid', 'IsSemiring') by an explicit operator @op :: a %U -> a %U -> a@
and packing them into @foreach@ bundles ('SemigroupBundle', 'MonoidBundle',
'SemiringBundle') lets generic proofs rewrite and compose operations cleanly
at both -O0 and -O2 without relying on class-method reduction.
-}

-- | Associativity of a binary operation.
type Associative :: forall a. (a %U -> a %U -> a) -> Type
type Associative @a op =
    foreach (x :: a) -> foreach (y :: a) -> foreach (z :: a) -> op (op x y) z :~: op x (op y z)

-- | Commutativity of a binary operation.
type Commutative :: forall a. (a %U -> a %U -> a) -> Type
type Commutative @a op =
    foreach (x :: a) -> foreach (y :: a) -> op x y :~: op y x

-- | Left identity element @e@ for @op@.
type LeftIdentity :: forall a. (a %U -> a %U -> a) -> a -> Type
type LeftIdentity @a op e = foreach (x :: a) -> op e x :~: x

-- | Right identity element @e@ for @op@.
type RightIdentity :: forall a. (a %U -> a %U -> a) -> a -> Type
type RightIdentity @a op e = foreach (x :: a) -> op x e :~: x

-- | Left absorbing element @z@ for @op@.
type LeftZero :: forall a. (a %U -> a %U -> a) -> a -> Type
type LeftZero @a op z = foreach (x :: a) -> op z x :~: z

-- | Right absorbing element @z@ for @op@.
type RightZero :: forall a. (a %U -> a %U -> a) -> a -> Type
type RightZero @a op z = foreach (x :: a) -> op x z :~: z

-- | Left distributivity of @mul@ over @add@.
type LeftDistributive :: forall a. (a %U -> a %U -> a) -> (a %U -> a %U -> a) -> Type
type LeftDistributive @a mulOp addOp =
    foreach (x :: a) ->
    foreach (y :: a) ->
    foreach (z :: a) ->
    mulOp x (addOp y z) :~: addOp (mulOp x y) (mulOp x z)

-- | Right distributivity of @mul@ over @add@.
type RightDistributive :: forall a. (a %U -> a %U -> a) -> (a %U -> a %U -> a) -> Type
type RightDistributive @a mulOp addOp =
    foreach (x :: a) ->
    foreach (y :: a) ->
    foreach (z :: a) ->
    mulOp (addOp x y) z :~: addOp (mulOp x z) (mulOp y z)

-- | Involution law for a unary operation.
type Involutive :: forall a. (a %U -> a) -> Type
type Involutive @a f = foreach (x :: a) -> f (f x) :~: x

-- | Idempotence law for a binary operation.
type Idempotent :: forall a. (a %U -> a %U -> a) -> Type
type Idempotent @a op = foreach (x :: a) -> op x x :~: x

-- | Witness that @op@ forms a semigroup on @a@.
data IsSemigroup (op :: a %U -> a %U -> a) where
    MkIsSemigroup :: Associative @a op -> IsSemigroup op

-- | Witness that @(op, e)@ forms a monoid on @a@.
data IsMonoid (op :: a %U -> a %U -> a) (e :: a) where
    MkIsMonoid ::
        IsSemigroup op ->
        LeftIdentity @a op e ->
        RightIdentity @a op e ->
        IsMonoid op e

-- | Witness that @(op, e)@ forms a commutative monoid on @a@.
data IsCommutativeMonoid (op :: a %U -> a %U -> a) (e :: a) where
    MkIsCommutativeMonoid ::
        IsMonoid op e ->
        Commutative @a op ->
        IsCommutativeMonoid op e

-- | Witness that @(add, zero, mul, one)@ forms a semiring on @a@.
data
    IsSemiring
        (addOp :: a %U -> a %U -> a)
        (zeroEl :: a)
        (mulOp :: a %U -> a %U -> a)
        (oneEl :: a)
    where
    MkIsSemiring ::
        IsCommutativeMonoid addOp zeroEl ->
        IsMonoid mulOp oneEl ->
        LeftDistributive @a mulOp addOp ->
        RightDistributive @a mulOp addOp ->
        LeftZero @a mulOp zeroEl ->
        RightZero @a mulOp zeroEl ->
        IsSemiring addOp zeroEl mulOp oneEl

-- | Witness that @(add, zero, mul, one)@ forms a commutative semiring on @a@.
data
    IsCommutativeSemiring
        (addOp :: a %U -> a %U -> a)
        (zeroEl :: a)
        (mulOp :: a %U -> a %U -> a)
        (oneEl :: a)
    where
    MkIsCommutativeSemiring ::
        IsSemiring addOp zeroEl mulOp oneEl ->
        Commutative @a mulOp ->
        IsCommutativeSemiring addOp zeroEl mulOp oneEl

-- | First-class semigroup bundle pairing an 'Inspect'-certified evaluator with 'IsSemigroup'.
data SemigroupBundle a where
    MkSemigroup ::
        forall a (op :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (op x y)) ->
        IsSemigroup op ->
        SemigroupBundle a

-- | First-class monoid bundle pairing an 'Inspect'-certified evaluator, identity, and 'IsMonoid'.
data MonoidBundle a where
    MkMonoid ::
        forall a (op :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (op x y)) ->
        foreach (e :: a) ->
        IsMonoid op e ->
        MonoidBundle a

-- | First-class commutative monoid bundle.
data CommutativeMonoidBundle a where
    MkCommutativeMonoid ::
        forall a (op :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (op x y)) ->
        foreach (e :: a) ->
        IsCommutativeMonoid op e ->
        CommutativeMonoidBundle a

-- | First-class semiring bundle.
data SemiringBundle a where
    MkSemiring ::
        forall a (addOp :: a %U -> a %U -> a) (mulOp :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (addOp x y)) ->
        foreach (zeroEl :: a) ->
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (mulOp x y)) ->
        foreach (oneEl :: a) ->
        IsSemiring addOp zeroEl mulOp oneEl ->
        SemiringBundle a

-- | Witness that @f@ preserves a semigroup operation.
data SemigroupHom (op1 :: a %U -> a %U -> a) (op2 :: b %U -> b %U -> b) (f :: a %U -> b) where
    MkSemigroupHom ::
        (foreach (x :: a) -> foreach (y :: a) -> f (op1 x y) :~: op2 (f x) (f y)) ->
        SemigroupHom op1 op2 f

-- | Witness that @f@ preserves both the binary operation and the identity of a monoid.
data
    MonoidHom
        (op1 :: a %U -> a %U -> a)
        (e1 :: a)
        (op2 :: b %U -> b %U -> b)
        (e2 :: b)
        (f :: a %U -> b)
    where
    MkMonoidHom ::
        (f e1 :~: e2) ->
        (foreach (x :: a) -> foreach (y :: a) -> f (op1 x y) :~: op2 (f x) (f y)) ->
        MonoidHom op1 e1 op2 e2 f

-- | Witness that @f@ preserves both monoid structures of a semiring.
data
    SemiringHom
        (add1 :: a %U -> a %U -> a)
        (z1 :: a)
        (mul1 :: a %U -> a %U -> a)
        (o1 :: a)
        (add2 :: b %U -> b %U -> b)
        (z2 :: b)
        (mul2 :: b %U -> b %U -> b)
        (o2 :: b)
        (f :: a %U -> b)
    where
    MkSemiringHom ::
        MonoidHom add1 z1 add2 z2 f ->
        MonoidHom mul1 o1 mul2 o2 f ->
        SemiringHom add1 z1 mul1 o1 add2 z2 mul2 o2 f

-- | Identity monoid homomorphism.
monoidHomId ::
    forall {a} (op :: a %U -> a %U -> a) (e :: a).
    MonoidHom op e op e id
monoidHomId = MkMonoidHom Refl (\_ _ -> Refl)

-- | Compose two monoid homomorphisms.
monoidHomComp ::
    forall
        {a}
        {b}
        {c}
        {op1 :: a %U -> a %U -> a}
        {e1 :: a}
        {op2 :: b %U -> b %U -> b}
        {e2 :: b}
        {op3 :: c %U -> c %U -> c}
        {e3 :: c}.
    foreach (g :: b -> c) ->
    foreach (f :: a -> b) ->
    MonoidHom op2 e2 op3 e3 g ->
    MonoidHom op1 e1 op2 e2 f ->
    MonoidHom op1 e1 op3 e3 (g . f)
monoidHomComp g f hG hF = case (hG, hF) of
    (MkMonoidHom gUnit gOp, MkMonoidHom fUnit fOp) ->
        MkMonoidHom
            (trans (cong g fUnit) gUnit)
            (\x y -> trans (cong g (fOp x y)) (gOp (f x) (f y)))

-- | List length 'size' is a monoid homomorphism from @([a], ++, [])@ to @(Nat, plus, Zero)@.
sizeMonoidHom :: forall a. MonoidHom ((++) @a) '[] plus Zero (size @a)
sizeMonoidHom = MkMonoidHom Refl lengthAppend

-- | Additive semigroup laws for 'Nat'.
natPlusIsSemigroup :: IsSemigroup plus
natPlusIsSemigroup = MkIsSemigroup plusAssoc

-- | Additive monoid laws for 'Nat'.
natPlusIsMonoid :: IsMonoid plus Zero
natPlusIsMonoid = MkIsMonoid natPlusIsSemigroup (\_ -> Refl) plusZero

-- | Additive commutative monoid laws for 'Nat'.
natPlusIsCommMonoid :: IsCommutativeMonoid plus Zero
natPlusIsCommMonoid = MkIsCommutativeMonoid natPlusIsMonoid plusComm

-- | Additive semigroup bundle for 'Nat'.
natPlusSemigroup :: SemigroupBundle Nat
natPlusSemigroup = MkSemigroup (\x y -> Reveal (plus x y) Refl) natPlusIsSemigroup

-- | Additive monoid bundle for 'Nat'.
natPlusMonoid :: MonoidBundle Nat
natPlusMonoid = MkMonoid (\x y -> Reveal (plus x y) Refl) Zero natPlusIsMonoid

-- | Additive commutative monoid bundle for 'Nat'.
natPlusCommMonoid :: CommutativeMonoidBundle Nat
natPlusCommMonoid = MkCommutativeMonoid (\x y -> Reveal (plus x y) Refl) Zero natPlusIsCommMonoid

-- | Multiplicative semigroup laws for 'Nat'.
natMulIsSemigroup :: IsSemigroup mul
natMulIsSemigroup = MkIsSemigroup mulAssoc

-- | Multiplicative monoid laws for 'Nat'.
natMulIsMonoid :: IsMonoid mul (Succ Zero)
natMulIsMonoid = MkIsMonoid natMulIsSemigroup mulOneL mulOneR

-- | Multiplicative commutative monoid laws for 'Nat'.
natMulIsCommMonoid :: IsCommutativeMonoid mul (Succ Zero)
natMulIsCommMonoid = MkIsCommutativeMonoid natMulIsMonoid mulComm

-- | Multiplicative semigroup bundle for 'Nat'.
natMulSemigroup :: SemigroupBundle Nat
natMulSemigroup = MkSemigroup (\x y -> Reveal (mul x y) Refl) natMulIsSemigroup

-- | Multiplicative monoid bundle for 'Nat'.
natMulMonoid :: MonoidBundle Nat
natMulMonoid = MkMonoid (\x y -> Reveal (mul x y) Refl) (Succ Zero) natMulIsMonoid

-- | Multiplicative commutative monoid bundle for 'Nat'.
natMulCommMonoid :: CommutativeMonoidBundle Nat
natMulCommMonoid = MkCommutativeMonoid (\x y -> Reveal (mul x y) Refl) (Succ Zero) natMulIsCommMonoid

-- | Semiring laws for @(Nat, plus, Zero, mul, Succ Zero)@.
natIsSemiring :: IsSemiring plus Zero mul (Succ Zero)
natIsSemiring =
    MkIsSemiring
        natPlusIsCommMonoid
        natMulIsMonoid
        mulDistribL
        mulDistribR
        (\_ -> Refl)
        mulZero

-- | Semiring bundle for 'Nat'.
natSemiring :: SemiringBundle Nat
natSemiring =
    MkSemiring
        (\x y -> Reveal (plus x y) Refl)
        Zero
        (\x y -> Reveal (mul x y) Refl)
        (Succ Zero)
        natIsSemiring

-- | Conjunctive commutative monoid bundle @(Bool, &&, True)@.
boolAndCommMonoid :: CommutativeMonoidBundle Bool
boolAndCommMonoid =
    MkCommutativeMonoid
        (\x y -> Reveal (x && y) Refl)
        True
        (MkIsCommutativeMonoid (MkIsMonoid (MkIsSemigroup andAssoc) andTrueL andTrueR) andComm)

-- | Disjunctive commutative monoid bundle @(Bool, ||, False)@.
boolOrCommMonoid :: CommutativeMonoidBundle Bool
boolOrCommMonoid =
    MkCommutativeMonoid
        (\x y -> Reveal (x || y) Refl)
        False
        (MkIsCommutativeMonoid (MkIsMonoid (MkIsSemigroup orAssoc) orFalseL orFalseR) orComm)

boolAndDistribOrL :: LeftDistributive @Bool (&&) (||)
boolAndDistribOrL False _ _ = Refl
boolAndDistribOrL True _ _ = Refl

boolAndDistribOrR :: RightDistributive @Bool (&&) (||)
boolAndDistribOrR False False _ = Refl
boolAndDistribOrR False True _ = Refl
boolAndDistribOrR True False False = Refl
boolAndDistribOrR True False True = Refl
boolAndDistribOrR True True False = Refl
boolAndDistribOrR True True True = Refl

-- | Boolean semiring bundle @(Bool, ||, False, &&, True)@.
boolSemiring :: SemiringBundle Bool
boolSemiring =
    MkSemiring
        (\x y -> Reveal (x || y) Refl)
        False
        (\x y -> Reveal (x && y) Refl)
        True
        ( MkIsSemiring
            (MkIsCommutativeMonoid (MkIsMonoid (MkIsSemigroup orAssoc) orFalseL orFalseR) orComm)
            (MkIsMonoid (MkIsSemigroup andAssoc) andTrueL andTrueR)
            boolAndDistribOrL
            boolAndDistribOrR
            (\_ -> Refl)
            andFalseR
        )

-- | Monoid bundle for ordinary lists @([a], ++, [])@.
listAppendMonoid :: forall a. MonoidBundle [a]
listAppendMonoid =
    MkMonoid
        (\xs ys -> Reveal (xs ++ ys) Refl)
        []
        (MkIsMonoid (MkIsSemigroup appendAssoc) (\_ -> Refl) appendNilR)

-- | Semigroup bundle for non-empty lists @(NonEmpty a, appendNE)@.
nonEmptyAppendSemigroup :: forall a. SemigroupBundle (NonEmpty a)
nonEmptyAppendSemigroup =
    MkSemigroup (\xs ys -> Reveal (appendNE xs ys) Refl) (MkIsSemigroup appendAssocNE)

appendOrderingAssoc :: Associative @Ordering appendOrdering
appendOrderingAssoc LT _ _ = Refl
appendOrderingAssoc EQ _ _ = Refl
appendOrderingAssoc GT _ _ = Refl

appendOrderingIdR :: RightIdentity @Ordering appendOrdering EQ
appendOrderingIdR LT = Refl
appendOrderingIdR EQ = Refl
appendOrderingIdR GT = Refl

-- | Lexicographic monoid bundle @(Ordering, appendOrdering, EQ)@.
orderingMonoid :: MonoidBundle Ordering
orderingMonoid =
    MkMonoid
        (\x y -> Reveal (appendOrdering x y) Refl)
        EQ
        (MkIsMonoid (MkIsSemigroup appendOrderingAssoc) (\_ -> Refl) appendOrderingIdR)

-- | Any two identities of the same binary operation are propositionally equal.
monoidUnitUnique ::
    forall {a} (op :: a %U -> a %U -> a).
    foreach (e1 :: a) ->
    foreach (e2 :: a) ->
    LeftIdentity @a op e1 ->
    RightIdentity @a op e2 ->
    e1 :~: e2
monoidUnitUnique e1 e2 idL1 idR2 = trans (sym (idR2 e1)) (idL1 e2)

-- | Interchange the two inner factors in an associative and commutative product.
commSwapMiddle ::
    forall {a} (op :: a %U -> a %U -> a).
    (foreach (u :: a) -> foreach (v :: a) -> Inspect (op u v)) ->
    Associative @a op ->
    Commutative @a op ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    foreach (z :: a) ->
    foreach (w :: a) ->
    op (op x y) (op z w) :~: op (op x z) (op y w)
commSwapMiddle evalOp assoc comm x y z w =
    case evalOp z w of
        Reveal zw eqZW -> case evalOp y w of
            Reveal yw eqYW ->
                case (eqZW, eqYW) of
                    (Refl, Refl) ->
                        trans
                            (assoc x y zw)
                            ( trans
                                ( cong
                                    (op x)
                                    ( trans
                                        (sym (assoc y z w))
                                        ( trans
                                            (cong (\k -> op k w) (comm y z))
                                            (assoc z y w)
                                        )
                                    )
                                )
                                (sym (assoc x z yw))
                            )

-- | Folding a monoid over @xs ++ ys@ combines the folds of @xs@ and @ys@.
foldrOpAppend ::
    forall {a}.
    foreach (op :: a -> a -> a) ->
    foreach (e :: a) ->
    IsMonoid op e ->
    foreach (xs :: [a]) ->
    foreach (ys :: [a]) ->
    foldrOp op e (xs ++ ys) :~: op (foldrOp op e xs) (foldrOp op e ys)
foldrOpAppend op e (MkIsMonoid _ idL _) [] ys = sym (idL (foldrOp op e ys))
foldrOpAppend op e m@(MkIsMonoid (MkIsSemigroup assoc) _ _) (x : xs) ys =
    trans
        (cong (op x) (foldrOpAppend op e m xs ys))
        (sym (assoc x (foldrOp op e xs) (foldrOp op e ys)))
