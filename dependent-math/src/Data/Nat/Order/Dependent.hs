{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Peano natural number order algebra ('LE', 'LTNat'), constructive
trichotomy ('Tri') and dichotomy ('Dich'), constructive apartness ('Neq'),
and additive order monotonicity laws.
-}
module Data.Nat.Order.Dependent (
    -- * Re-exported Peano order relations and core laws
    LE (..),
    LTNat,
    leRefl,
    leTrans,
    leAntisym,
    leSuccR,
    invLESucc,
    decLE,

    -- * Strict and non-strict order laws
    ltZeroSucc,
    ltSucc,
    invLTSucc,
    ltToLe,
    ltSuccR,
    leToLtSucc,
    ltSuccToLe,
    ltTrans,
    ltLeTrans,
    leLtTrans,
    ltIrrefl,
    ltAsym,
    ltNotEq,
    leZeroInv,
    notLtZero,
    decLT,

    -- * Constructive trichotomy and dichotomy
    Tri (..),
    tri,
    triGtToLt,
    Dich (..),
    dich,

    -- * Constructive apartness
    Neq (..),
    neqIrrefl,
    neqSym,
    neqToNotEq,
    notEqToNeq,
    decNeq,

    -- * Additive order monotonicity and zero cancellation
    leAddR,
    leAddL,
    ltAddR,
    addLeL,
    addLeR,
    addLe,
    addLtL,
    addLtR,
    addLtLe,
    addLeLt,
    addZeroL,
    addZeroR,
) where

import Data.Decision (Dec (..), Not, absurd)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), plus (..))
import Data.Nat.Dependent.Properties (
    decLE,
    invLESucc,
    leAntisym,
    leRefl,
    leSuccR,
    leTrans,
 )
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude ()

-- | 'Zero' is strictly less than every successor.
ltZeroSucc :: forall {n :: Nat}. LTNat Zero (Succ n)
ltZeroSucc = LESucc LEZero

-- | 'Succ' preserves strict inequality.
ltSucc :: forall {m :: Nat} {n :: Nat}. LTNat m n -> LTNat (Succ m) (Succ n)
ltSucc = LESucc

-- | Invert strict inequality under two 'Succ' constructors.
invLTSucc :: forall {m :: Nat} {n :: Nat}. LTNat (Succ m) (Succ n) -> LTNat m n
invLTSucc = invLESucc

-- | Weaken strict inequality @LTNat m n@ to non-strict inequality @LE m n@.
ltToLe :: forall {m :: Nat} {n :: Nat}. LTNat m n -> LE m n
ltToLe (LESucc LEZero) = LEZero
ltToLe (LESucc (LESucc lt)) = LESucc (ltToLe (LESucc lt))

-- | Step the upper bound of a strict inequality by one successor.
ltSuccR :: forall {m :: Nat} {n :: Nat}. LTNat m n -> LTNat m (Succ n)
ltSuccR = leSuccR

-- | Lift @LE m n@ to @LTNat m (Succ n)@.
leToLtSucc :: forall {m :: Nat} {n :: Nat}. LE m n -> LTNat m (Succ n)
leToLtSucc = LESucc

-- | Lower @LTNat m (Succ n)@ to @LE m n@.
ltSuccToLe :: forall {m :: Nat} {n :: Nat}. LTNat m (Succ n) -> LE m n
ltSuccToLe = invLESucc

-- | Transitivity of strict inequality.
ltTrans :: forall {a :: Nat} {b :: Nat} {c :: Nat}. LTNat a b -> LTNat b c -> LTNat a c
ltTrans ab bc = leTrans ab (ltToLe bc)

-- | Compose a strict inequality with a non-strict inequality.
ltLeTrans :: forall {a :: Nat} {b :: Nat} {c :: Nat}. LTNat a b -> LE b c -> LTNat a c
ltLeTrans = leTrans

-- | Compose a non-strict inequality with a strict inequality.
leLtTrans :: forall {a :: Nat} {b :: Nat} {c :: Nat}. LE a b -> LTNat b c -> LTNat a c
leLtTrans ab bc = leTrans (LESucc ab) bc

-- | Strict inequality on Peano naturals is irreflexive.
ltIrrefl :: forall {n :: Nat}. Not (LTNat n n)
ltIrrefl (LESucc lt) = ltIrrefl lt

-- | Strict inequality is asymmetric.
ltAsym :: forall {m :: Nat} {n :: Nat}. LTNat m n -> Not (LTNat n m)
ltAsym mn nm = ltIrrefl (ltTrans mn nm)

-- | Strict inequality implies inequality.
ltNotEq :: forall {m :: Nat} {n :: Nat}. LTNat m n -> Not (m :~: n)
ltNotEq lt Refl = ltIrrefl lt

-- | Any natural less than or equal to 'Zero' equals 'Zero'.
leZeroInv :: forall {n :: Nat}. LE n Zero -> n :~: Zero
leZeroInv LEZero = Refl

-- | No natural is strictly less than 'Zero'.
notLtZero :: forall {n :: Nat}. Not (LTNat n Zero)
notLtZero = \case {}

-- | Decide whether @LTNat m n@ holds for any two runtime naturals.
decLT :: foreach (m :: Nat) -> foreach (n :: Nat) -> Dec (LTNat m n)
decLT m n = decLE (Succ m) n

{- | Constructive trichotomy view on Peano naturals. The 'TriGt' branch carries
the predecessor @k@ of @m@ together with @m :~: Succ k@ and @LE n k@.
-}
data Tri (m :: Nat) (n :: Nat) where
    TriLt :: forall {m :: Nat} {n :: Nat}. LTNat m n -> Tri m n
    TriEq :: forall {m :: Nat} {n :: Nat}. (m :~: n) -> Tri m n
    TriGt ::
        forall {m :: Nat} {n :: Nat}.
        foreach (k :: Nat) ->
        (m :~: Succ k) ->
        LE n k ->
        Tri m n

-- | Compare two runtime Peano naturals constructively via 'Tri'.
tri :: foreach (m :: Nat) -> foreach (n :: Nat) -> Tri m n
tri Zero Zero = TriEq Refl
tri Zero (Succ _) = TriLt ltZeroSucc
tri (Succ k) Zero = TriGt k Refl LEZero
tri (Succ m) (Succ n) = case tri m n of
    TriLt lt -> TriLt (LESucc lt)
    TriEq Refl -> TriEq Refl
    TriGt k Refl le -> TriGt (Succ k) Refl (LESucc le)

-- | Extract @LTNat n m@ from the predecessor witness of 'TriGt'.
triGtToLt :: forall {m :: Nat} {n :: Nat} {k :: Nat}. (m :~: Succ k) -> LE n k -> LTNat n m
triGtToLt Refl le = LESucc le

-- | Constructive dichotomy view: either @LE m n@ or @LTNat n m@.
data Dich (m :: Nat) (n :: Nat) where
    DichLe :: forall {m :: Nat} {n :: Nat}. LE m n -> Dich m n
    DichGt :: forall {m :: Nat} {n :: Nat}. LTNat n m -> Dich m n

-- | Compare two runtime Peano naturals constructively via 'Dich'.
dich :: foreach (m :: Nat) -> foreach (n :: Nat) -> Dich m n
dich m n = case tri m n of
    TriLt lt -> DichLe (ltToLe lt)
    TriEq Refl -> DichLe (leRefl m)
    TriGt _ eq le -> DichGt (triGtToLt eq le)

-- | Constructive apartness witness between two Peano naturals.
data Neq (m :: Nat) (n :: Nat) where
    NeqLt :: forall {m :: Nat} {n :: Nat}. LTNat m n -> Neq m n
    NeqGt :: forall {m :: Nat} {n :: Nat}. LTNat n m -> Neq m n

-- | Constructive apartness is irreflexive.
neqIrrefl :: forall {n :: Nat}. Not (Neq n n)
neqIrrefl (NeqLt lt) = ltIrrefl lt
neqIrrefl (NeqGt gt) = ltIrrefl gt

-- | Constructive apartness is symmetric.
neqSym :: forall {m :: Nat} {n :: Nat}. Neq m n -> Neq n m
neqSym (NeqLt lt) = NeqGt lt
neqSym (NeqGt gt) = NeqLt gt

-- | Constructive apartness implies propositional inequality.
neqToNotEq :: forall {m :: Nat} {n :: Nat}. Neq m n -> Not (m :~: n)
neqToNotEq (NeqLt lt) eq = ltNotEq lt eq
neqToNotEq (NeqGt gt) Refl = ltIrrefl gt

-- | Convert propositional inequality on Peano naturals to constructive apartness.
notEqToNeq :: foreach (m :: Nat) -> foreach (n :: Nat) -> Not (m :~: n) -> Neq m n
notEqToNeq m n neq = case tri m n of
    TriLt lt -> NeqLt lt
    TriEq eq -> absurd (neq eq)
    TriGt _ eq le -> NeqGt (triGtToLt eq le)

-- | Decide constructive apartness for any two runtime Peano naturals.
decNeq :: foreach (m :: Nat) -> foreach (n :: Nat) -> Dec (Neq m n)
decNeq m n = case tri m n of
    TriLt lt -> Yes (NeqLt lt)
    TriEq Refl -> No neqIrrefl
    TriGt _ eq le -> Yes (NeqGt (triGtToLt eq le))

-- | Every natural is at most its sum with any right addend.
leAddR :: forall (n :: Nat). foreach (m :: Nat) -> LE m (plus m n)
leAddR Zero = LEZero
leAddR (Succ m) = LESucc (leAddR @n m)

-- | Every natural is at most its sum with any left addend.
leAddL :: foreach (m :: Nat) -> foreach (n :: Nat) -> LE n (plus m n)
leAddL Zero n = leRefl n
leAddL (Succ m) n = leSuccR (leAddL m n)

-- | Adding a positive right addend strictly increases a natural number.
ltAddR :: foreach (m :: Nat) -> forall {n :: Nat}. LTNat Zero n -> LTNat m (plus m n)
ltAddR Zero pos = pos
ltAddR (Succ m) pos = LESucc (ltAddR m pos)

-- | Addition on the left preserves 'LE'.
addLeL :: foreach (k :: Nat) -> forall {m :: Nat} {n :: Nat}. LE m n -> LE (plus k m) (plus k n)
addLeL Zero mn = mn
addLeL (Succ k) mn = LESucc (addLeL k mn)

-- | Addition on the right preserves 'LE'.
addLeR ::
    forall {m :: Nat}.
    foreach (n :: Nat) ->
    LE m n ->
    foreach (k :: Nat) ->
    LE (plus m k) (plus n k)
addLeR n mn k = addLe n mn (leRefl k)

-- | Pointwise monotonicity of 'plus' under 'LE'.
addLe ::
    forall {a :: Nat}.
    foreach (b :: Nat) ->
    forall {c :: Nat} {d :: Nat}.
    LE a b ->
    LE c d ->
    LE (plus a c) (plus b d)
addLe Zero LEZero cd = cd
addLe (Succ b) LEZero cd = leSuccR (addLe b LEZero cd)
addLe (Succ b) (LESucc ab) cd = LESucc (addLe b ab cd)

-- | Addition on the left preserves strict inequality.
addLtL :: foreach (k :: Nat) -> forall {m :: Nat} {n :: Nat}. LTNat m n -> LTNat (plus k m) (plus k n)
addLtL Zero mn = mn
addLtL (Succ k) mn = LESucc (addLtL k mn)

-- | Addition on the right preserves strict inequality.
addLtR ::
    forall {m :: Nat}.
    foreach (n :: Nat) ->
    LTNat m n ->
    foreach (k :: Nat) ->
    LTNat (plus m k) (plus n k)
addLtR (Succ n) (LESucc mn) k = LESucc (addLeR n mn k)

-- | Combining strict left inequality with non-strict right inequality gives strict inequality.
addLtLe ::
    forall {a :: Nat}.
    foreach (b :: Nat) ->
    forall {c :: Nat} {d :: Nat}.
    LTNat a b ->
    LE c d ->
    LTNat (plus a c) (plus b d)
addLtLe Zero lt _ = case lt of {}
addLtLe (Succ b) (LESucc ab) cd = LESucc (addLe b ab cd)

-- | Combining non-strict left inequality with strict right inequality gives strict inequality.
addLeLt ::
    forall {a :: Nat}.
    foreach (b :: Nat) ->
    LE a b ->
    forall {c :: Nat} {d :: Nat}.
    LTNat c d ->
    LTNat (plus a c) (plus b d)
addLeLt Zero LEZero cd = cd
addLeLt (Succ b) LEZero cd = leSuccR (addLeLt b LEZero cd)
addLeLt (Succ b) (LESucc ab) cd = LESucc (addLeLt b ab cd)

-- | If @plus a b :~: Zero@, then @a :~: Zero@.
addZeroL :: foreach (a :: Nat) -> forall {b :: Nat}. plus a b :~: Zero -> a :~: Zero
addZeroL Zero Refl = Refl
addZeroL (Succ _) eq = case eq of {}

-- | If @plus a b :~: Zero@, then @b :~: Zero@.
addZeroR :: foreach (a :: Nat) -> forall {b :: Nat}. plus a b :~: Zero -> b :~: Zero
addZeroR Zero Refl = Refl
addZeroR (Succ _) eq = case eq of {}
