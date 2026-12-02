{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Well-founded relations via the accessibility predicate t'Acc', strong
(course-of-values) induction on 'Nat' and arbitrary well-founded relations,
and inverse-image / measure pullbacks.
-}
module Data.Relation.WellFounded.Dependent (
    -- * Accessibility and well-foundedness
    Acc (..),
    WellFounded,
    accStep,
    accInd,
    strongInd,

    -- * Natural number well-foundedness
    wfNat,
    strongIndNat,

    -- * Inverse image and measure pullbacks
    InvImage (..),
    invImageAcc,
    invImageWf,
    measureWf,
    measureInd,
) where

import Data.Decision (absurd)
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Order.Dependent (leRefl, ltLeTrans, ltSuccToLe, notLtZero)
import Data.Type.Equality.Dependent (Inspect (..), Matchability, U, (:~:) (Refl))
import Prelude ()

{- Note [Well-founded recursion via accessibility]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An element @x@ is accessible under a relation @r@ (witnessed by @Acc r x@) when
every @r@-predecessor @y@ of @x@ is itself accessible. Because every inductive
inhabitant of t'Acc' is a finite well-founded tree, structural recursion on
@Acc r x@ terminates on every well-founded relation without extra fuel
parameters.

Both t'Acc' and 'InvImage' are matchability-polymorphic in the relation @r@ so
they work uniformly for inductive relations (such as 'LE' and 'InvImage') and
type-synonym relations (such as 'LTNat').

For 'Nat', 'wfNat' constructs @Acc LTNat n@ by structural recursion on an upper
bound @n@ maintaining @LE m n@. Pullbacks along any measure @f :: a %m -> Nat@
reuse 'wfNat' through 'InvImage' and 'invImageAcc'.
-}

-- | Accessibility predicate: @x@ is accessible under @r@ if every @r@-predecessor @y@ is accessible.
type Acc ::
    forall {a} {m :: Matchability}.
    (a %m -> a %m -> Type) ->
    a ->
    Type
data Acc r x where
    Acc ::
        forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} {x :: a}.
        (forall {y :: a}. r y x -> Acc r y) ->
        Acc r x

-- | Well-foundedness of @r@: every retained element @x@ is accessible under @r@.
type WellFounded ::
    forall a {m :: Matchability}.
    (a %m -> a %m -> Type) ->
    Type
type WellFounded @a r =
    foreach (x :: a) -> Acc r x

-- | Project accessibility of an @r@-predecessor @y@ from @Acc r x@.
accStep ::
    forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} {x :: a} {y :: a}.
    Acc r x ->
    r y x ->
    Acc r y
accStep (Acc prev) yx = prev yx

{- | Well-founded induction driven by an explicit accessibility witness @Acc r x@.
See Note [Well-founded recursion via accessibility].
-}
accInd ::
    forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} (p :: a %U -> Type).
    (foreach (x :: a) -> (foreach (y :: a) -> r y x -> p y) -> p x) ->
    foreach (x :: a) ->
    Acc r x ->
    p x
accInd step x (Acc prev) = step x (\y yx -> accInd @p step y (prev yx))

-- | Well-founded (strong) induction over any well-founded relation @r@.
strongInd ::
    forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} (p :: a %U -> Type).
    WellFounded r ->
    (foreach (x :: a) -> (foreach (y :: a) -> r y x -> p y) -> p x) ->
    foreach (x :: a) ->
    p x
strongInd wf step x = accInd @p step x (wf x)

wfNatGo :: foreach (n :: Nat) -> forall {m :: Nat}. LE m n -> Acc LTNat m
wfNatGo Zero LEZero = Acc (\lt -> absurd (notLtZero lt))
wfNatGo (Succ n) le = Acc (\lt -> wfNatGo n (ltSuccToLe (ltLeTrans lt le)))

-- | The strict order 'LTNat' on 'Nat' is well-founded.
wfNat :: WellFounded LTNat
wfNat n = wfNatGo n (leRefl n)

-- | Strong (course-of-values) induction on 'Nat'.
strongIndNat ::
    forall (p :: Nat %U -> Type).
    (foreach (n :: Nat) -> (foreach (m :: Nat) -> LTNat m n -> p m) -> p n) ->
    foreach (n :: Nat) ->
    p n
strongIndNat step n = strongInd @p wfNat step n

-- | Inverse image of relation @r@ along @f@: @InvImage r f x y@ holds when @r (f x) (f y)@.
type InvImage ::
    forall {a} {b} {mr :: Matchability} {mf :: Matchability}.
    (b %mr -> b %mr -> Type) ->
    (a %mf -> b) ->
    a ->
    a ->
    Type
newtype InvImage r f x y
    = MkInvImage (r (f x) (f y))

-- | Pull back accessibility of @f x@ under @r@ to accessibility of @x@ under @InvImage r f@.
invImageAcc ::
    forall {a} {b} {mr :: Matchability} {mf :: Matchability} {r :: b %mr -> b %mr -> Type} (f :: a %mf -> b) {x :: a}.
    Acc r (f x) ->
    Acc (InvImage r f) x
invImageAcc (Acc prev) = Acc (\(MkInvImage yx) -> invImageAcc @f (prev yx))

-- | Pull back well-foundedness of @r@ along @f@ using an indexed runtime evaluator for @f@.
invImageWf ::
    forall {a} {b} {mr :: Matchability} {mf :: Matchability} {r :: b %mr -> b %mr -> Type} (f :: a %mf -> b).
    (foreach (x :: a) -> Inspect (f x)) ->
    WellFounded r ->
    WellFounded (InvImage r f)
invImageWf evalF wfR x = case evalF x of
    Reveal fx Refl -> invImageAcc @f (wfR fx)

-- | Every 'Nat'-valued measure @f@ with an indexed evaluator induces a well-founded relation.
measureWf ::
    forall {a} {mf :: Matchability} (f :: a %mf -> Nat).
    (foreach (x :: a) -> Inspect (f x)) ->
    WellFounded (InvImage LTNat f)
measureWf evalF = invImageWf @f evalF wfNat

-- | Well-founded induction over a 'Nat'-valued measure @f@.
measureInd ::
    forall {a} {mf :: Matchability} (f :: a %mf -> Nat) (p :: a %U -> Type).
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> (foreach (y :: a) -> LTNat (f y) (f x) -> p y) -> p x) ->
    foreach (x :: a) ->
    p x
measureInd evalF step =
    strongInd @p (measureWf @f evalF) (\x ih -> step x (\y lt -> ih y (MkInvImage lt)))
