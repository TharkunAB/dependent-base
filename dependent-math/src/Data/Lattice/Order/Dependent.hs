{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Verified join-semilattices, meet-semilattices, bounded lattices, ordered
monoids, join/meet-induced partial orders, generic lattice theorems, and
canonical @Bool@ and @Nat@ instances.
-}
module Data.Lattice.Order.Dependent (
    -- * Lattice law types and induced order witnesses
    Absorptive,
    JoinLE (..),
    MeetLE (..),

    -- * Parameterized lattice and ordered-monoid records
    IsJoinSemilattice (..),
    IsBoundedJoinSemilattice (..),
    IsMeetSemilattice (..),
    IsBoundedMeetSemilattice (..),
    IsLattice (..),
    IsBoundedLattice (..),
    IsOrderedMonoid (..),

    -- * First-class bundles
    JoinSemilatticeBundle (..),
    BoundedJoinSemilatticeBundle (..),
    MeetSemilatticeBundle (..),
    BoundedMeetSemilatticeBundle (..),
    LatticeBundle (..),
    BoundedLatticeBundle (..),
    OrderedMonoidBundle (..),

    -- * Generic join-semilattice and lattice theorems
    joinLERefl,
    joinLEAntisym,
    joinLETrans,
    joinUpperL,
    joinUpperR,
    joinLeastUpper,
    joinMono,
    botIsLeast,
    topIsGreatest,
    joinLEToMeetLE,
    meetLEToJoinLE,
    boundedJoinIsCommMonoid,
    orderedMonoidMono2,

    -- * Canonical instances
    boolIsJoinSemilattice,
    boolIsBoundedJoinSemilattice,
    boolIsMeetSemilattice,
    boolIsBoundedMeetSemilattice,
    boolIsLattice,
    boolIsBoundedLattice,
    boolBoundedLattice,
    natMaxAssoc,
    natMaxComm,
    natMaxIdem,
    natMaxZeroL,
    natMaxZeroR,
    natMinAssoc,
    natMinComm,
    natMinIdem,
    natMaxMinAbsorb,
    natMinMaxAbsorb,
    natMaxIsBoundedJoinSemilattice,
    natMaxBoundedJoinSemilattice,
    natMinIsMeetSemilattice,
    natIsLattice,
    natLattice,
    natMaxJoinLEToLE,
    natLEToMaxJoinLE,
    natPlusIsOrderedMonoid,
    natPlusOrderedMonoid,
) where

import Data.Algebra.Dependent (
    Associative,
    Commutative,
    Idempotent,
    IsCommutativeMonoid (..),
    IsMonoid (..),
    IsSemigroup (..),
    LeftIdentity,
    RightIdentity,
    natPlusIsMonoid,
 )
import Data.Bool.Dependent (
    Bool (..),
    andAssoc,
    andComm,
    andTrueL,
    andTrueR,
    orAssoc,
    orComm,
    orFalseL,
    orFalseR,
    (&&) (..),
    (||) (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..), maxNat (..), minNat (..), plus (..))
import Data.Nat.Order.Dependent (addLe, leRefl, leTrans)
import Data.Relation.Dependent (Reflexive, Transitive)
import Data.Type.Equality.Dependent (Inspect (..), U, cong, cong2, sym, trans, (:~:) (Refl))
import Prelude ()

{- Note [Algebraic lattices and induced partial orders]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Like "Data.Algebra.Dependent", this module parameterizes lattice law records
by explicit operators @join :: a %U -> a %U -> a@ and @meet :: a %U -> a %U -> a@
so generic theorems reduce cleanly at both -O0 and -O2 without relying on
class-method reduction in types.

A join-semilattice induces a canonical partial order @JoinLE join x y@ defined
as @join x y :~: y@; dually, a meet-semilattice induces @MeetLE meet x y@
defined as @meet x y :~: x@. In any lattice satisfying both absorption laws,
'joinLEToMeetLE' and 'meetLEToJoinLE' establish that the two orders coincide.
-}

-- | Absorption law: @op1 x (op2 x y) :~: x@ for all @x@ and @y@.
type Absorptive :: forall a. (a %U -> a %U -> a) -> (a %U -> a %U -> a) -> Type
type Absorptive @a op1 op2 =
    foreach (x :: a) -> foreach (y :: a) -> op1 x (op2 x y) :~: x

-- | Partial order induced by a join operation: @x <= y@ iff @join x y == y@.
type JoinLE :: forall {a}. (a %U -> a %U -> a) -> a -> a -> Type
data JoinLE join x y where
    MkJoinLE ::
        forall {a} {join :: a %U -> a %U -> a} {x :: a} {y :: a}.
        join x y :~: y ->
        JoinLE join x y

-- | Partial order induced by a meet operation: @x <= y@ iff @meet x y == x@.
type MeetLE :: forall {a}. (a %U -> a %U -> a) -> a -> a -> Type
data MeetLE meet x y where
    MkMeetLE ::
        forall {a} {meet :: a %U -> a %U -> a} {x :: a} {y :: a}.
        meet x y :~: x ->
        MeetLE meet x y

-- | Law record for a join-semilattice @(a, join)@.
type IsJoinSemilattice :: forall (a :: Type) -> (a %U -> a %U -> a) -> Type
data IsJoinSemilattice a join where
    MkIsJoinSemilattice ::
        forall (a :: Type) (join :: a %U -> a %U -> a).
        { joinAssoc :: Associative @a join
        , joinComm :: Commutative @a join
        , joinIdem :: Idempotent @a join
        } ->
        IsJoinSemilattice a join

-- | Law record for a bounded join-semilattice @(a, join, bot)@.
type IsBoundedJoinSemilattice :: forall (a :: Type) -> (a %U -> a %U -> a) -> a -> Type
data IsBoundedJoinSemilattice a join bot where
    MkIsBoundedJoinSemilattice ::
        forall (a :: Type) (join :: a %U -> a %U -> a) (bot :: a).
        { bJoinSemilattice :: IsJoinSemilattice a join
        , bJoinBotL :: LeftIdentity @a join bot
        , bJoinBotR :: RightIdentity @a join bot
        } ->
        IsBoundedJoinSemilattice a join bot

-- | Law record for a meet-semilattice @(a, meet)@.
type IsMeetSemilattice :: forall (a :: Type) -> (a %U -> a %U -> a) -> Type
data IsMeetSemilattice a meet where
    MkIsMeetSemilattice ::
        forall (a :: Type) (meet :: a %U -> a %U -> a).
        { meetAssoc :: Associative @a meet
        , meetComm :: Commutative @a meet
        , meetIdem :: Idempotent @a meet
        } ->
        IsMeetSemilattice a meet

-- | Law record for a bounded meet-semilattice @(a, meet, top)@.
type IsBoundedMeetSemilattice :: forall (a :: Type) -> (a %U -> a %U -> a) -> a -> Type
data IsBoundedMeetSemilattice a meet top where
    MkIsBoundedMeetSemilattice ::
        forall (a :: Type) (meet :: a %U -> a %U -> a) (top :: a).
        { bMeetSemilattice :: IsMeetSemilattice a meet
        , bMeetTopL :: LeftIdentity @a meet top
        , bMeetTopR :: RightIdentity @a meet top
        } ->
        IsBoundedMeetSemilattice a meet top

-- | Law record for an algebraic lattice @(a, join, meet)@.
type IsLattice :: forall (a :: Type) -> (a %U -> a %U -> a) -> (a %U -> a %U -> a) -> Type
data IsLattice a join meet where
    MkIsLattice ::
        forall (a :: Type) (join :: a %U -> a %U -> a) (meet :: a %U -> a %U -> a).
        { latJoin :: IsJoinSemilattice a join
        , latMeet :: IsMeetSemilattice a meet
        , latAbsorbJoinMeet :: Absorptive @a join meet
        , latAbsorbMeetJoin :: Absorptive @a meet join
        } ->
        IsLattice a join meet

-- | Law record for a bounded algebraic lattice @(a, join, bot, meet, top)@.
type IsBoundedLattice ::
    forall (a :: Type) ->
    (a %U -> a %U -> a) ->
    a ->
    (a %U -> a %U -> a) ->
    a ->
    Type
data IsBoundedLattice a join bot meet top where
    MkIsBoundedLattice ::
        forall
            (a :: Type)
            (join :: a %U -> a %U -> a)
            (bot :: a)
            (meet :: a %U -> a %U -> a)
            (top :: a).
        { bLatBoundedJoin :: IsBoundedJoinSemilattice a join bot
        , bLatBoundedMeet :: IsBoundedMeetSemilattice a meet top
        , bLatAbsorbJoinMeet :: Absorptive @a join meet
        , bLatAbsorbMeetJoin :: Absorptive @a meet join
        } ->
        IsBoundedLattice a join bot meet top

-- | Law record for a preordered monoid @(a, op, e, le)@ monotone in both arguments.
type IsOrderedMonoid ::
    forall (a :: Type) ->
    (a %U -> a %U -> a) ->
    a ->
    (a -> a -> Type) ->
    Type
data IsOrderedMonoid a op e le where
    MkIsOrderedMonoid ::
        forall (a :: Type) (op :: a %U -> a %U -> a) (e :: a) (le :: a -> a -> Type).
        IsMonoid op e ->
        Reflexive @a le ->
        Transitive @a le ->
        (foreach (x1 :: a) -> foreach (x2 :: a) -> foreach (y :: a) -> le x1 x2 -> le (op x1 y) (op x2 y)) ->
        (foreach (x :: a) -> foreach (y1 :: a) -> foreach (y2 :: a) -> le y1 y2 -> le (op x y1) (op x y2)) ->
        IsOrderedMonoid a op e le

-- | First-class join-semilattice bundle pairing an 'Inspect'-certified evaluator with 'IsJoinSemilattice'.
data JoinSemilatticeBundle (a :: Type) where
    MkJoinSemilatticeBundle ::
        forall (a :: Type) (join :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (join x y)) ->
        IsJoinSemilattice a join ->
        JoinSemilatticeBundle a

-- | First-class bounded join-semilattice bundle.
data BoundedJoinSemilatticeBundle (a :: Type) where
    MkBoundedJoinSemilatticeBundle ::
        forall (a :: Type) (join :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (join x y)) ->
        foreach (bot :: a) ->
        IsBoundedJoinSemilattice a join bot ->
        BoundedJoinSemilatticeBundle a

-- | First-class meet-semilattice bundle.
data MeetSemilatticeBundle (a :: Type) where
    MkMeetSemilatticeBundle ::
        forall (a :: Type) (meet :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (meet x y)) ->
        IsMeetSemilattice a meet ->
        MeetSemilatticeBundle a

-- | First-class bounded meet-semilattice bundle.
data BoundedMeetSemilatticeBundle (a :: Type) where
    MkBoundedMeetSemilatticeBundle ::
        forall (a :: Type) (meet :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (meet x y)) ->
        foreach (top :: a) ->
        IsBoundedMeetSemilattice a meet top ->
        BoundedMeetSemilatticeBundle a

-- | First-class algebraic lattice bundle.
data LatticeBundle (a :: Type) where
    MkLatticeBundle ::
        forall (a :: Type) (join :: a %U -> a %U -> a) (meet :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (join x y)) ->
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (meet x y)) ->
        IsLattice a join meet ->
        LatticeBundle a

-- | First-class bounded lattice bundle.
data BoundedLatticeBundle (a :: Type) where
    MkBoundedLatticeBundle ::
        forall (a :: Type) (join :: a %U -> a %U -> a) (meet :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (join x y)) ->
        foreach (bot :: a) ->
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (meet x y)) ->
        foreach (top :: a) ->
        IsBoundedLattice a join bot meet top ->
        BoundedLatticeBundle a

-- | First-class ordered monoid bundle for a preorder @le@.
type OrderedMonoidBundle :: forall (a :: Type) -> (a -> a -> Type) -> Type
data OrderedMonoidBundle a le where
    MkOrderedMonoidBundle ::
        forall (a :: Type) (le :: a -> a -> Type) (op :: a %U -> a %U -> a).
        (foreach (x :: a) -> foreach (y :: a) -> Inspect (op x y)) ->
        foreach (e :: a) ->
        IsOrderedMonoid a op e le ->
        OrderedMonoidBundle a le

-- | Reflexivity of the join-induced partial order.
joinLERefl ::
    forall {a} {join :: a %U -> a %U -> a}.
    IsJoinSemilattice a join ->
    foreach (x :: a) ->
    JoinLE join x x
joinLERefl jl x = MkJoinLE (joinIdem jl x)

-- | Antisymmetry of the join-induced partial order.
joinLEAntisym ::
    forall {a} {join :: a %U -> a %U -> a}.
    IsJoinSemilattice a join ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    JoinLE join x y ->
    JoinLE join y x ->
    x :~: y
joinLEAntisym jl x y (MkJoinLE xy) (MkJoinLE yx) =
    trans (sym yx) (trans (joinComm jl y x) xy)

-- | Transitivity of the join-induced partial order.
joinLETrans ::
    forall {a} {join :: a %U -> a %U -> a}.
    IsJoinSemilattice a join ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    foreach (z :: a) ->
    JoinLE join x y ->
    JoinLE join y z ->
    JoinLE join x z
joinLETrans jl x y z (MkJoinLE xy) (MkJoinLE yz) =
    MkJoinLE (trans step1 (trans step2 (trans step3 yz)))
  where
    step1 :: join x z :~: join x (join y z)
    step1 = case yz of Refl -> Refl

    step2 :: join x (join y z) :~: join (join x y) z
    step2 = sym (joinAssoc jl x y z)

    step3 :: join (join x y) z :~: join y z
    step3 = cong2 join xy Refl

-- | @x <= join x y@ in any join-semilattice.
joinUpperL ::
    forall {a} {join :: a %U -> a %U -> a}.
    IsJoinSemilattice a join ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    JoinLE join x (join x y)
joinUpperL jl x y =
    MkJoinLE (trans (sym (joinAssoc jl x x y)) (cong2 join (joinIdem jl x) Refl))

-- | @y <= join x y@ in any join-semilattice.
joinUpperR ::
    forall {a} {join :: a %U -> a %U -> a}.
    IsJoinSemilattice a join ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    JoinLE join y (join x y)
joinUpperR jl x y =
    case joinComm jl x y of
        Refl -> joinUpperL jl y x

-- | @join x y@ is the least upper bound of @x@ and @y@.
joinLeastUpper ::
    forall {a} {join :: a %U -> a %U -> a}.
    IsJoinSemilattice a join ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    foreach (z :: a) ->
    JoinLE join x z ->
    JoinLE join y z ->
    JoinLE join (join x y) z
joinLeastUpper jl x y z (MkJoinLE xz) (MkJoinLE yz) =
    MkJoinLE
        ( trans
            (joinAssoc jl x y z)
            ( case yz of
                Refl -> xz
            )
        )

-- | Monotonicity of @join@ in both arguments under @JoinLE@.
joinMono ::
    forall {a} {join :: a %U -> a %U -> a}.
    IsJoinSemilattice a join ->
    foreach (x1 :: a) ->
    foreach (x2 :: a) ->
    foreach (y1 :: a) ->
    foreach (y2 :: a) ->
    (foreach (u :: a) -> foreach (v :: a) -> Inspect (join u v)) ->
    JoinLE join x1 x2 ->
    JoinLE join y1 y2 ->
    JoinLE join (join x1 y1) (join x2 y2)
joinMono jl x1 x2 y1 y2 evalJoin lx ly =
    case evalJoin x2 y2 of
        Reveal j2 Refl ->
            joinLeastUpper
                jl
                x1
                y1
                j2
                (joinLETrans jl x1 x2 j2 lx (joinUpperL jl x2 y2))
                (joinLETrans jl y1 y2 j2 ly (joinUpperR jl x2 y2))

-- | The bottom element of a bounded join-semilattice is least under @JoinLE@.
botIsLeast ::
    forall {a} {join :: a %U -> a %U -> a} {bot :: a}.
    IsBoundedJoinSemilattice a join bot ->
    foreach (x :: a) ->
    JoinLE join bot x
botIsLeast bjl x = MkJoinLE (bJoinBotL bjl x)

-- | The top element of a bounded lattice is greatest under @JoinLE@.
topIsGreatest ::
    forall {a} {join :: a %U -> a %U -> a} {bot :: a} {meet :: a %U -> a %U -> a} {top :: a}.
    IsBoundedLattice a join bot meet top ->
    foreach (x :: a) ->
    foreach (topVal :: a) ->
    topVal :~: top ->
    JoinLE join x top
topIsGreatest bl x topVal Refl =
    let jl = bJoinSemilattice (bLatBoundedJoin bl)
     in MkJoinLE
            ( trans
                (joinComm jl x topVal)
                ( case sym (bMeetTopL (bLatBoundedMeet bl) x) of
                    Refl -> bLatAbsorbJoinMeet bl topVal x
                )
            )

-- | In any lattice, @JoinLE join x y@ implies @MeetLE meet x y@.
joinLEToMeetLE ::
    forall {a} {join :: a %U -> a %U -> a} {meet :: a %U -> a %U -> a}.
    IsLattice a join meet ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    JoinLE join x y ->
    MeetLE meet x y
joinLEToMeetLE lat x y (MkJoinLE xy) =
    MkMeetLE
        ( case sym xy of
            Refl -> latAbsorbMeetJoin lat x y
        )

-- | In any lattice, @MeetLE meet x y@ implies @JoinLE join x y@.
meetLEToJoinLE ::
    forall {a} {join :: a %U -> a %U -> a} {meet :: a %U -> a %U -> a}.
    IsLattice a join meet ->
    foreach (x :: a) ->
    foreach (y :: a) ->
    MeetLE meet x y ->
    JoinLE join x y
meetLEToJoinLE lat x y (MkMeetLE xy) =
    MkJoinLE (trans (joinComm (latJoin lat) x y) (trans step2 (trans step3 (latAbsorbJoinMeet lat y x))))
  where
    step2 :: join y x :~: join y (meet x y)
    step2 = case xy of Refl -> Refl

    step3 :: join y (meet x y) :~: join y (meet y x)
    step3 = case meetComm (latMeet lat) x y of Refl -> Refl

-- | Every bounded join-semilattice forms a commutative monoid.
boundedJoinIsCommMonoid ::
    forall {a} {join :: a %U -> a %U -> a} {bot :: a}.
    IsBoundedJoinSemilattice a join bot ->
    IsCommutativeMonoid join bot
boundedJoinIsCommMonoid bjl =
    let jl = bJoinSemilattice bjl
     in MkIsCommutativeMonoid
            ( MkIsMonoid
                (MkIsSemigroup (joinAssoc jl))
                (bJoinBotL bjl)
                (bJoinBotR bjl)
            )
            (joinComm jl)

-- | Combine left and right monotonicity of an ordered monoid into joint monotonicity.
orderedMonoidMono2 ::
    forall {a} {op :: a %U -> a %U -> a} {e :: a} {le :: a -> a -> Type}.
    IsOrderedMonoid a op e le ->
    foreach (x1 :: a) ->
    foreach (x2 :: a) ->
    foreach (y1 :: a) ->
    foreach (y2 :: a) ->
    le x1 x2 ->
    le y1 y2 ->
    le (op x1 y1) (op x2 y2)
orderedMonoidMono2 (MkIsOrderedMonoid _ _ tr monoL monoR) x1 x2 y1 y2 lx ly =
    tr (monoL x1 x2 y1 lx) (monoR x2 y1 y2 ly)

boolOrIdem :: Idempotent @Bool (||)
boolOrIdem False = Refl
boolOrIdem True = Refl

boolAndIdem :: Idempotent @Bool (&&)
boolAndIdem False = Refl
boolAndIdem True = Refl

-- | Canonical join-semilattice on @(Bool, (||))@.
boolIsJoinSemilattice :: IsJoinSemilattice Bool (||)
boolIsJoinSemilattice = MkIsJoinSemilattice orAssoc orComm boolOrIdem

-- | Canonical bounded join-semilattice on @(Bool, (||), False)@.
boolIsBoundedJoinSemilattice :: IsBoundedJoinSemilattice Bool (||) False
boolIsBoundedJoinSemilattice = MkIsBoundedJoinSemilattice boolIsJoinSemilattice orFalseL orFalseR

-- | Canonical meet-semilattice on @(Bool, (&&))@.
boolIsMeetSemilattice :: IsMeetSemilattice Bool (&&)
boolIsMeetSemilattice = MkIsMeetSemilattice andAssoc andComm boolAndIdem

-- | Canonical bounded meet-semilattice on @(Bool, (&&), True)@.
boolIsBoundedMeetSemilattice :: IsBoundedMeetSemilattice Bool (&&) True
boolIsBoundedMeetSemilattice = MkIsBoundedMeetSemilattice boolIsMeetSemilattice andTrueL andTrueR

boolAbsorbOrAnd :: Absorptive @Bool (||) (&&)
boolAbsorbOrAnd False _ = Refl
boolAbsorbOrAnd True _ = Refl

boolAbsorbAndOr :: Absorptive @Bool (&&) (||)
boolAbsorbAndOr False _ = Refl
boolAbsorbAndOr True _ = Refl

-- | Canonical algebraic lattice on @(Bool, (||), (&&))@.
boolIsLattice :: IsLattice Bool (||) (&&)
boolIsLattice = MkIsLattice boolIsJoinSemilattice boolIsMeetSemilattice boolAbsorbOrAnd boolAbsorbAndOr

-- | Canonical bounded lattice on @(Bool, (||), False, (&&), True)@.
boolIsBoundedLattice :: IsBoundedLattice Bool (||) False (&&) True
boolIsBoundedLattice =
    MkIsBoundedLattice
        boolIsBoundedJoinSemilattice
        boolIsBoundedMeetSemilattice
        boolAbsorbOrAnd
        boolAbsorbAndOr

-- | Packaged bounded lattice bundle for @Bool@.
boolBoundedLattice :: BoundedLatticeBundle Bool
boolBoundedLattice =
    MkBoundedLatticeBundle
        (\x y -> Reveal (x || y) Refl)
        False
        (\x y -> Reveal (x && y) Refl)
        True
        boolIsBoundedLattice

-- | Associativity of 'maxNat'.
natMaxAssoc :: Associative @Nat maxNat
natMaxAssoc Zero _ _ = Refl
natMaxAssoc (Succ _) Zero _ = Refl
natMaxAssoc (Succ _) (Succ _) Zero = Refl
natMaxAssoc (Succ x) (Succ y) (Succ z) = cong Succ (natMaxAssoc x y z)

-- | Commutativity of 'maxNat'.
natMaxComm :: Commutative @Nat maxNat
natMaxComm Zero Zero = Refl
natMaxComm Zero (Succ _) = Refl
natMaxComm (Succ _) Zero = Refl
natMaxComm (Succ x) (Succ y) = cong Succ (natMaxComm x y)

-- | Idempotence of 'maxNat'.
natMaxIdem :: Idempotent @Nat maxNat
natMaxIdem Zero = Refl
natMaxIdem (Succ x) = cong Succ (natMaxIdem x)

-- | Left bottom identity for 'maxNat'.
natMaxZeroL :: LeftIdentity @Nat maxNat Zero
natMaxZeroL _ = Refl

-- | Right bottom identity for 'maxNat'.
natMaxZeroR :: RightIdentity @Nat maxNat Zero
natMaxZeroR Zero = Refl
natMaxZeroR (Succ _) = Refl

-- | Associativity of 'minNat'.
natMinAssoc :: Associative @Nat minNat
natMinAssoc Zero _ _ = Refl
natMinAssoc (Succ _) Zero _ = Refl
natMinAssoc (Succ _) (Succ _) Zero = Refl
natMinAssoc (Succ x) (Succ y) (Succ z) = cong Succ (natMinAssoc x y z)

-- | Commutativity of 'minNat'.
natMinComm :: Commutative @Nat minNat
natMinComm Zero Zero = Refl
natMinComm Zero (Succ _) = Refl
natMinComm (Succ _) Zero = Refl
natMinComm (Succ x) (Succ y) = cong Succ (natMinComm x y)

-- | Idempotence of 'minNat'.
natMinIdem :: Idempotent @Nat minNat
natMinIdem Zero = Refl
natMinIdem (Succ x) = cong Succ (natMinIdem x)

-- | Absorption law: @maxNat x (minNat x y) :~: x@.
natMaxMinAbsorb :: Absorptive @Nat maxNat minNat
natMaxMinAbsorb Zero _ = Refl
natMaxMinAbsorb (Succ _) Zero = Refl
natMaxMinAbsorb (Succ x) (Succ y) = cong Succ (natMaxMinAbsorb x y)

-- | Absorption law: @minNat x (maxNat x y) :~: x@.
natMinMaxAbsorb :: Absorptive @Nat minNat maxNat
natMinMaxAbsorb Zero _ = Refl
natMinMaxAbsorb (Succ x) Zero = cong Succ (natMinIdem x)
natMinMaxAbsorb (Succ x) (Succ y) = cong Succ (natMinMaxAbsorb x y)

-- | Canonical bounded join-semilattice on @(Nat, maxNat, Zero)@.
natMaxIsBoundedJoinSemilattice :: IsBoundedJoinSemilattice Nat maxNat Zero
natMaxIsBoundedJoinSemilattice =
    MkIsBoundedJoinSemilattice
        (MkIsJoinSemilattice natMaxAssoc natMaxComm natMaxIdem)
        natMaxZeroL
        natMaxZeroR

-- | Packaged bounded join-semilattice bundle for @(Nat, maxNat, Zero)@.
natMaxBoundedJoinSemilattice :: BoundedJoinSemilatticeBundle Nat
natMaxBoundedJoinSemilattice =
    MkBoundedJoinSemilatticeBundle
        (\x y -> Reveal (maxNat x y) Refl)
        Zero
        natMaxIsBoundedJoinSemilattice

-- | Canonical meet-semilattice on @(Nat, minNat)@.
natMinIsMeetSemilattice :: IsMeetSemilattice Nat minNat
natMinIsMeetSemilattice = MkIsMeetSemilattice natMinAssoc natMinComm natMinIdem

-- | Canonical unbounded lattice on @(Nat, maxNat, minNat)@.
natIsLattice :: IsLattice Nat maxNat minNat
natIsLattice =
    MkIsLattice
        (bJoinSemilattice natMaxIsBoundedJoinSemilattice)
        natMinIsMeetSemilattice
        natMaxMinAbsorb
        natMinMaxAbsorb

-- | Packaged lattice bundle for @(Nat, maxNat, minNat)@.
natLattice :: LatticeBundle Nat
natLattice =
    MkLatticeBundle
        (\x y -> Reveal (maxNat x y) Refl)
        (\x y -> Reveal (minNat x y) Refl)
        natIsLattice

-- | The @maxNat@-induced order implies Peano 'LE'.
natMaxJoinLEToLE :: foreach (x :: Nat) -> foreach (y :: Nat) -> JoinLE maxNat x y -> LE x y
natMaxJoinLEToLE Zero _ _ = LEZero
natMaxJoinLEToLE (Succ _) Zero (MkJoinLE eq) = case eq of {}
natMaxJoinLEToLE (Succ x) (Succ y) (MkJoinLE eq) =
    LESucc (natMaxJoinLEToLE x y (MkJoinLE (predCong eq)))
  where
    predCong :: forall {m :: Nat} {n :: Nat}. Succ m :~: Succ n -> m :~: n
    predCong Refl = Refl

-- | Peano 'LE' implies the @maxNat@-induced order.
natLEToMaxJoinLE :: foreach (x :: Nat) -> foreach (y :: Nat) -> LE x y -> JoinLE maxNat x y
natLEToMaxJoinLE Zero _ LEZero = MkJoinLE Refl
natLEToMaxJoinLE (Succ _) Zero le = case le of {}
natLEToMaxJoinLE (Succ x) (Succ y) le =
    case le of
        LESucc le' ->
            case natLEToMaxJoinLE x y le' of
                MkJoinLE eq -> MkJoinLE (cong Succ eq)

-- | Canonical ordered monoid on @(Nat, plus, Zero, LE)@.
natPlusIsOrderedMonoid :: IsOrderedMonoid Nat plus Zero LE
natPlusIsOrderedMonoid =
    MkIsOrderedMonoid
        natPlusIsMonoid
        leRefl
        leTrans
        (\_ x2 y lx -> addLe x2 lx (leRefl y))
        (\x _ _ ly -> addLe x (leRefl x) ly)

-- | Packaged ordered monoid bundle for @(Nat, plus, Zero, LE)@.
natPlusOrderedMonoid :: OrderedMonoidBundle Nat LE
natPlusOrderedMonoid =
    MkOrderedMonoidBundle
        (\x y -> Reveal (plus x y) Refl)
        Zero
        natPlusIsOrderedMonoid
