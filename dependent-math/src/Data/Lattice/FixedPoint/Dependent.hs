{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Constructive finite-height Kleene and Knaster-Tarski fixed points
('leastPrefixedPoint', 'greatestPostfixedPoint') with slack-measure
termination, soundness, minimality/maximality, and pointwise list lifting.
-}
module Data.Lattice.FixedPoint.Dependent (
    -- * Fixed-point witnesses and finite-height systems
    IsLeastPrefixedPoint (..),
    LeastPrefixedPoint,
    FiniteHeightSystem (..),
    lfpLoop,
    leastPrefixedPoint,

    -- * Invariant-guarded fixed-point systems
    IsInvLeastPrefixedPoint (..),
    InvLeastPrefixedPoint,
    InvFiniteHeightSystem (..),
    invLfpLoop,
    invLeastPrefixedPoint,

    -- * Dual greatest postfixed point
    IsGreatestPostfixedPoint (..),
    GreatestPostfixedPoint,
    DualFiniteHeightSystem (..),
    OpLE (..),
    greatestPostfixedPoint,

    -- * Invariant-guarded dual greatest postfixed point
    IsInvGreatestPostfixedPoint (..),
    InvGreatestPostfixedPoint,
    InvDualFiniteHeightSystem (..),
    invGreatestPostfixedPoint,

    -- * Pointwise list lifting
    ListLE (..),
    listLERefl,
    listLETrans,
    listDecEqLe,
    listSlack (..),
    listSlackLe,
    listSlackStrict,
) where

import Data.Decision (Dec (..), Not, absurd)
import Data.Kind (Type)
import Data.Lattice.FixedPoint.Dependent.Internal (listSlack (..))
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Order.Dependent (
    addLe,
    addLeLt,
    addLtLe,
    leRefl,
    ltLeTrans,
    ltSuccToLe,
    notLtZero,
 )
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), U, cong, (:~:) (Refl))
import Prelude ()

{- Note [Slack-bounded Kleene fixed points]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Given a preorder @le :: a -> a -> Type@ on @a@ with a bottom element @bot@,
an inflationary monotone operator @step :: a %U -> a@, decidable equality on
comparable pairs, and a rank measure @slack :: a %U -> Nat@ that strictly
decreases on every strict upward step, iterating @step@ from @bot@ terminates
in at most @slack bot@ steps.

'lfpLoop' recurses structurally on @foreach (fuel :: Nat)@ while maintaining
the invariant @LE (slack x) fuel@ and the minimality invariant
@forall q. le (step q) q -> le x q@. Using matchable @le :: a -> a -> Type@
allows GHC to infer implicit endpoints on transitivity and monotonicity calls,
while packing runtime evaluators into @Inspect (step x)@ and @Inspect (slack x)@
lets @step@ and @slack@ be any functions without passing higher-order calls to
retained positions.
-}

-- | Proof that @fp@ is a least prefixed point of @step@ under preorder @le@.
data
    IsLeastPrefixedPoint
        (a :: Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (fp :: a)
    where
    MkIsLeastPrefixedPoint ::
        forall a (le :: a -> a -> Type) (step :: a %U -> a) (fp :: a).
        le (step fp) fp ->
        (forall {q :: a}. le (step q) q -> le fp q) ->
        IsLeastPrefixedPoint a le step fp

-- | A runtime element paired with a proof that it is the least prefixed point of @step@.
type LeastPrefixedPoint
    (a :: Type)
    (le :: a -> a -> Type)
    (step :: a %U -> a) =
    some (fp :: a) | IsLeastPrefixedPoint a le step fp

-- | Specification of an inflationary monotone operator on a finite-height preorder.
data
    FiniteHeightSystem
        (a :: Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (slack :: a %U -> Nat)
    where
    MkFiniteHeightSystem ::
        forall a (le :: a -> a -> Type) (step :: a %U -> a) (slack :: a %U -> Nat).
        -- | Reflexivity of @le@.
        (foreach (x :: a) -> le x x) ->
        -- | Transitivity of @le@.
        (forall {x :: a} {y :: a} {z :: a}. le x y -> le y z -> le x z) ->
        -- | Indexed runtime evaluator for @step@.
        (foreach (x :: a) -> Inspect (step x)) ->
        -- | Indexed runtime evaluator for @slack@.
        (foreach (x :: a) -> Inspect (slack x)) ->
        -- | Inflationarity: @x <= step x@.
        (foreach (x :: a) -> le x (step x)) ->
        -- | Monotonicity: @x <= y@ implies @step x <= step y@.
        (forall {x :: a} {y :: a}. le x y -> le (step x) (step y)) ->
        -- | Decidable equality on comparable pairs @le x y@.
        (foreach (x :: a) -> foreach (y :: a) -> le x y -> Dec (x :~: y)) ->
        -- | Strict decrease of @slack@ along strict upward steps.
        ( foreach (x :: a) ->
          foreach (y :: a) ->
          le x y ->
          Not (x :~: y) ->
          LTNat (slack y) (slack x)
        ) ->
        FiniteHeightSystem a le step slack

{- | Bounded Kleene iteration from an element @x@ below every prefixed point
with @LE (slack x) fuel@. See Note [Slack-bounded Kleene fixed points].
-}
lfpLoop ::
    forall a (le :: a -> a -> Type) (step :: a %U -> a) (slack :: a %U -> Nat).
    FiniteHeightSystem a le step slack ->
    foreach (fuel :: Nat) ->
    foreach (x :: a) ->
    LE (slack x) fuel ->
    (forall {q :: a}. le (step q) q -> le x q) ->
    LeastPrefixedPoint a le step
lfpLoop sys@(MkFiniteHeightSystem refl trans evalStep _ infl mono decEqLe slackStrict) fuel x bound belowAll =
    case evalStep x of
        Reveal sx Refl ->
            case decEqLe x sx (infl x) of
                Yes eq -> case eq of
                    Refl -> Pair x (MkIsLeastPrefixedPoint (refl x) belowAll)
                No neq ->
                    let ltFuel :: LTNat (slack sx) fuel
                        ltFuel = ltLeTrans (slackStrict x sx (infl x) neq) bound
                     in case fuel of
                            Zero -> absurd (notLtZero ltFuel)
                            Succ fuel' ->
                                lfpLoop
                                    sys
                                    fuel'
                                    sx
                                    (ltSuccToLe ltFuel)
                                    (\qPre -> trans (mono (belowAll qPre)) qPre)

{- | Compute the least prefixed point of an inflationary monotone operator
starting from bottom element @bot@.
-}
leastPrefixedPoint ::
    forall a (le :: a -> a -> Type) (step :: a %U -> a) (slack :: a %U -> Nat).
    FiniteHeightSystem a le step slack ->
    foreach (bot :: a) ->
    (forall {q :: a}. le bot q) ->
    LeastPrefixedPoint a le step
leastPrefixedPoint sys@(MkFiniteHeightSystem _ _ _ evalSlack _ _ _ _) bot botLeast =
    case evalSlack bot of
        Reveal fuel Refl ->
            lfpLoop sys fuel bot (leRefl fuel) (\_ -> botLeast)

-- | Proof that @fp@ satisfies invariant @inv@, is a fixed point of @step@, and lies below every @sound@ target.
data
    IsInvLeastPrefixedPoint
        (a :: Type)
        (inv :: a %U -> Type)
        (sound :: a %U -> Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (fp :: a)
    where
    MkIsInvLeastPrefixedPoint ::
        forall a (inv :: a %U -> Type) (sound :: a %U -> Type) (le :: a -> a -> Type) (step :: a %U -> a) (fp :: a).
        inv fp ->
        step fp :~: fp ->
        (forall {q :: a}. sound q -> le fp q) ->
        IsInvLeastPrefixedPoint a inv sound le step fp

-- | A runtime element paired with its invariant-guarded least-fixed-point proof.
type InvLeastPrefixedPoint
    (a :: Type)
    (inv :: a %U -> Type)
    (sound :: a %U -> Type)
    (le :: a -> a -> Type)
    (step :: a %U -> a) =
    some (fp :: a) | IsInvLeastPrefixedPoint a inv sound le step fp

{- | Specification of an invariant-preserving finite-height iteration system
whose inflationarity, dominance against @sound@ targets, equality decision,
and slack decrease only need to hold on states satisfying @inv@.
-}
data
    InvFiniteHeightSystem
        (a :: Type)
        (inv :: a %U -> Type)
        (sound :: a %U -> Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (slack :: a %U -> Nat)
    where
    MkInvFiniteHeightSystem ::
        forall
            a
            (inv :: a %U -> Type)
            (sound :: a %U -> Type)
            (le :: a -> a -> Type)
            (step :: a %U -> a)
            (slack :: a %U -> Nat).
        -- | Indexed runtime evaluator for @step@.
        (foreach (x :: a) -> Inspect (step x)) ->
        -- | Indexed runtime evaluator for @slack@.
        (foreach (x :: a) -> Inspect (slack x)) ->
        -- | Preservation of invariant @inv@ across @step@.
        (foreach (x :: a) -> inv x -> inv (step x)) ->
        -- | Inflationarity on invariant-satisfying states.
        (foreach (x :: a) -> inv x -> le x (step x)) ->
        -- | Dominance preservation against @sound@ targets.
        ( foreach (x :: a) ->
          forall {q :: a}.
          inv x ->
          sound q ->
          le x q ->
          le (step x) q
        ) ->
        -- | Decidable equality on comparable invariant-satisfying pairs.
        ( foreach (x :: a) ->
          foreach (y :: a) ->
          inv x ->
          inv y ->
          le x y ->
          Dec (x :~: y)
        ) ->
        -- | Strict decrease of @slack@ along strict upward steps between invariant states.
        ( foreach (x :: a) ->
          foreach (y :: a) ->
          inv x ->
          inv y ->
          le x y ->
          Not (x :~: y) ->
          LTNat (slack y) (slack x)
        ) ->
        InvFiniteHeightSystem a inv sound le step slack

-- | Bounded Kleene iteration preserving invariant @inv@ and dominance below all @sound@ targets.
invLfpLoop ::
    forall
        a
        (inv :: a %U -> Type)
        (sound :: a %U -> Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (slack :: a %U -> Nat).
    InvFiniteHeightSystem a inv sound le step slack ->
    foreach (fuel :: Nat) ->
    foreach (x :: a) ->
    inv x ->
    LE (slack x) fuel ->
    (forall {q :: a}. sound q -> le x q) ->
    InvLeastPrefixedPoint a inv sound le step
invLfpLoop sys@(MkInvFiniteHeightSystem evalStep _ invPres infl dom decEqLe slackStrict) fuel x invX bound belowAll =
    case evalStep x of
        Reveal sx Refl ->
            let invSx :: inv sx
                invSx = invPres x invX
                stepLe :: le x sx
                stepLe = infl x invX
             in case decEqLe x sx invX invSx stepLe of
                    Yes eq -> case eq of
                        Refl -> Pair x (MkIsInvLeastPrefixedPoint invX Refl belowAll)
                    No neq ->
                        let ltFuel :: LTNat (slack sx) fuel
                            ltFuel = ltLeTrans (slackStrict x sx invX invSx stepLe neq) bound
                         in case fuel of
                                Zero -> absurd (notLtZero ltFuel)
                                Succ fuel' ->
                                    invLfpLoop
                                        sys
                                        fuel'
                                        sx
                                        invSx
                                        (ltSuccToLe ltFuel)
                                        (\sq -> dom x invX sq (belowAll sq))

{- | Compute an invariant-guarded least fixed point starting from @bot@,
preserving @inv@ and lying below every @sound@ target.
-}
invLeastPrefixedPoint ::
    forall
        a
        (inv :: a %U -> Type)
        (sound :: a %U -> Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (slack :: a %U -> Nat).
    InvFiniteHeightSystem a inv sound le step slack ->
    foreach (bot :: a) ->
    inv bot ->
    (forall {q :: a}. sound q -> le bot q) ->
    InvLeastPrefixedPoint a inv sound le step
invLeastPrefixedPoint sys@(MkInvFiniteHeightSystem _ evalSlack _ _ _ _ _) bot invBot botBelow =
    case evalSlack bot of
        Reveal fuel Refl ->
            invLfpLoop sys fuel bot invBot (leRefl fuel) botBelow

-- | Proof that @fp@ is a greatest postfixed point of @step@ under preorder @le@.
data
    IsGreatestPostfixedPoint
        (a :: Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (fp :: a)
    where
    MkIsGreatestPostfixedPoint ::
        forall a (le :: a -> a -> Type) (step :: a %U -> a) (fp :: a).
        le fp (step fp) ->
        (forall {q :: a}. le q (step q) -> le q fp) ->
        IsGreatestPostfixedPoint a le step fp

-- | A runtime element paired with a proof that it is the greatest postfixed point of @step@.
type GreatestPostfixedPoint
    (a :: Type)
    (le :: a -> a -> Type)
    (step :: a %U -> a) =
    some (fp :: a) | IsGreatestPostfixedPoint a le step fp

-- | Opposite preorder swapping the arguments of @le@.
newtype OpLE (le :: a -> a -> Type) (x :: a) (y :: a) = MkOpLE (le y x)

-- | Dual specification of a deflationary monotone operator on a finite-height preorder.
data
    DualFiniteHeightSystem
        (a :: Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (slack :: a %U -> Nat)
    where
    MkDualFiniteHeightSystem ::
        forall a (le :: a -> a -> Type) (step :: a %U -> a) (slack :: a %U -> Nat).
        (foreach (x :: a) -> le x x) ->
        (forall {x :: a} {y :: a} {z :: a}. le x y -> le y z -> le x z) ->
        (foreach (x :: a) -> Inspect (step x)) ->
        (foreach (x :: a) -> Inspect (slack x)) ->
        (foreach (x :: a) -> le (step x) x) ->
        (forall {x :: a} {y :: a}. le x y -> le (step x) (step y)) ->
        (foreach (x :: a) -> foreach (y :: a) -> le y x -> Dec (x :~: y)) ->
        ( foreach (x :: a) ->
          foreach (y :: a) ->
          le y x ->
          Not (x :~: y) ->
          LTNat (slack y) (slack x)
        ) ->
        DualFiniteHeightSystem a le step slack

{- | Compute the greatest postfixed point of a deflationary monotone operator
starting from top element @top@ by dualizing to 'leastPrefixedPoint'.
-}
greatestPostfixedPoint ::
    forall a (le :: a -> a -> Type) (step :: a %U -> a) (slack :: a %U -> Nat).
    DualFiniteHeightSystem a le step slack ->
    foreach (top :: a) ->
    (forall {q :: a}. le q top) ->
    GreatestPostfixedPoint a le step
greatestPostfixedPoint
    (MkDualFiniteHeightSystem refl trans evalStep evalSlack defl mono decEqGe slackStrict)
    top
    topGreatest =
        let dualSys :: FiniteHeightSystem a (OpLE le) step slack
            dualSys =
                MkFiniteHeightSystem
                    (\x -> MkOpLE (refl x))
                    (\(MkOpLE yx) (MkOpLE zy) -> MkOpLE (trans zy yx))
                    evalStep
                    evalSlack
                    (\x -> MkOpLE (defl x))
                    (\(MkOpLE yx) -> MkOpLE (mono yx))
                    (\x y (MkOpLE yx) -> decEqGe x y yx)
                    (\x y (MkOpLE yx) neq -> slackStrict x y yx neq)
         in case leastPrefixedPoint dualSys top (MkOpLE topGreatest) of
                Pair fp (MkIsLeastPrefixedPoint (MkOpLE post) maxAll) ->
                    Pair
                        fp
                        ( MkIsGreatestPostfixedPoint
                            post
                            (\qPost -> case maxAll (MkOpLE qPost) of MkOpLE qFp -> qFp)
                        )

-- | Proof that @fp@ satisfies invariant @inv@, is a fixed point of @step@, and lies above every @sound@ target.
data
    IsInvGreatestPostfixedPoint
        (a :: Type)
        (inv :: a %U -> Type)
        (sound :: a %U -> Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (fp :: a)
    where
    MkIsInvGreatestPostfixedPoint ::
        forall a (inv :: a %U -> Type) (sound :: a %U -> Type) (le :: a -> a -> Type) (step :: a %U -> a) (fp :: a).
        inv fp ->
        step fp :~: fp ->
        (forall {q :: a}. sound q -> le q fp) ->
        IsInvGreatestPostfixedPoint a inv sound le step fp

-- | A runtime element paired with its invariant-guarded greatest-fixed-point proof.
type InvGreatestPostfixedPoint
    (a :: Type)
    (inv :: a %U -> Type)
    (sound :: a %U -> Type)
    (le :: a -> a -> Type)
    (step :: a %U -> a) =
    some (fp :: a) | IsInvGreatestPostfixedPoint a inv sound le step fp

{- | Dual specification of an invariant-preserving deflationary finite-height
iteration system whose deflationarity, dominance above @sound@ targets,
equality decision, and slack decrease only need to hold on states satisfying
@inv@.
-}
data
    InvDualFiniteHeightSystem
        (a :: Type)
        (inv :: a %U -> Type)
        (sound :: a %U -> Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (slack :: a %U -> Nat)
    where
    MkInvDualFiniteHeightSystem ::
        forall
            a
            (inv :: a %U -> Type)
            (sound :: a %U -> Type)
            (le :: a -> a -> Type)
            (step :: a %U -> a)
            (slack :: a %U -> Nat).
        -- | Indexed runtime evaluator for @step@.
        (foreach (x :: a) -> Inspect (step x)) ->
        -- | Indexed runtime evaluator for @slack@.
        (foreach (x :: a) -> Inspect (slack x)) ->
        -- | Preservation of invariant @inv@ across @step@.
        (foreach (x :: a) -> inv x -> inv (step x)) ->
        -- | Deflationarity on invariant-satisfying states: @step x <= x@.
        (foreach (x :: a) -> inv x -> le (step x) x) ->
        -- | Dominance preservation above @sound@ targets: @q <= x@ implies @q <= step x@.
        ( foreach (x :: a) ->
          forall {q :: a}.
          inv x ->
          sound q ->
          le q x ->
          le q (step x)
        ) ->
        -- | Decidable equality on comparable invariant-satisfying pairs @y <= x@.
        ( foreach (x :: a) ->
          foreach (y :: a) ->
          inv x ->
          inv y ->
          le y x ->
          Dec (x :~: y)
        ) ->
        -- | Strict decrease of @slack@ along strict downward steps between invariant states.
        ( foreach (x :: a) ->
          foreach (y :: a) ->
          inv x ->
          inv y ->
          le y x ->
          Not (x :~: y) ->
          LTNat (slack y) (slack x)
        ) ->
        InvDualFiniteHeightSystem a inv sound le step slack

{- | Compute an invariant-guarded greatest fixed point starting from @top@,
preserving @inv@ and lying above every @sound@ target, by dualizing via
'OpLE' to 'invLeastPrefixedPoint'.
-}
invGreatestPostfixedPoint ::
    forall
        a
        (inv :: a %U -> Type)
        (sound :: a %U -> Type)
        (le :: a -> a -> Type)
        (step :: a %U -> a)
        (slack :: a %U -> Nat).
    InvDualFiniteHeightSystem a inv sound le step slack ->
    foreach (top :: a) ->
    inv top ->
    (forall {q :: a}. sound q -> le q top) ->
    InvGreatestPostfixedPoint a inv sound le step
invGreatestPostfixedPoint
    (MkInvDualFiniteHeightSystem evalStep evalSlack invPres defl dom decEqGe slackStrict)
    top
    invTop
    topAbove =
        let dualSys :: InvFiniteHeightSystem a inv sound (OpLE le) step slack
            dualSys =
                MkInvFiniteHeightSystem
                    evalStep
                    evalSlack
                    invPres
                    (\x invX -> MkOpLE (defl x invX))
                    (\x invX sq (MkOpLE qLeX) -> MkOpLE (dom x invX sq qLeX))
                    (\x y invX invY (MkOpLE yLeX) -> decEqGe x y invX invY yLeX)
                    (\x y invX invY (MkOpLE yLeX) neq -> slackStrict x y invX invY yLeX neq)
         in case invLeastPrefixedPoint dualSys top invTop (\sq -> MkOpLE (topAbove sq)) of
                Pair fp (MkIsInvLeastPrefixedPoint invFp eqFp aboveAll) ->
                    Pair
                        fp
                        ( MkIsInvGreatestPostfixedPoint
                            invFp
                            eqFp
                            (\sq -> case aboveAll sq of MkOpLE qLeFp -> qLeFp)
                        )

-- | Pointwise lifting of a binary preorder @le@ to equal-length lists.
data ListLE (le :: a -> a -> Type) (xs :: [a]) (ys :: [a]) where
    ListLENil :: ListLE le '[] '[]
    ListLECons ::
        forall {a} {le :: a -> a -> Type} {x :: a} {y :: a} {xs :: [a]} {ys :: [a]}.
        le x y ->
        ListLE le xs ys ->
        ListLE le (x : xs) (y : ys)

-- | Reflexivity of pointwise list order 'ListLE'.
listLERefl ::
    forall {a} {le :: a -> a -> Type}.
    (foreach (x :: a) -> le x x) ->
    foreach (xs :: [a]) ->
    ListLE le xs xs
listLERefl _ [] = ListLENil
listLERefl r (x : xs) = ListLECons (r x) (listLERefl r xs)

-- | Transitivity of pointwise list order 'ListLE'.
listLETrans ::
    forall {a} {le :: a -> a -> Type} {xs :: [a]} {ys :: [a]} {zs :: [a]}.
    (forall {x :: a} {y :: a} {z :: a}. le x y -> le y z -> le x z) ->
    ListLE le xs ys ->
    ListLE le ys zs ->
    ListLE le xs zs
listLETrans _ ListLENil ListLENil = ListLENil
listLETrans tr (ListLECons xy xys) (ListLECons yz yzs) =
    ListLECons (tr xy yz) (listLETrans tr xys yzs)

-- | Lift decidable equality on comparable pairs to equal-length lists under 'ListLE'.
listDecEqLe ::
    forall {a} {le :: a -> a -> Type}.
    (foreach (x :: a) -> foreach (y :: a) -> le x y -> Dec (x :~: y)) ->
    foreach (xs :: [a]) ->
    foreach (ys :: [a]) ->
    ListLE le xs ys ->
    Dec (xs :~: ys)
listDecEqLe decXY xs ys leXY = case xs of
    [] -> case ys of
        [] -> Yes Refl
        _ : _ -> case leXY of {}
    x : xs' -> case ys of
        [] -> case leXY of {}
        y : ys' -> case leXY of
            ListLECons xy xys -> case decXY x y xy of
                No notXY -> No (\case Refl -> notXY Refl)
                Yes Refl -> case listDecEqLe decXY xs' ys' xys of
                    Yes Refl -> Yes Refl
                    No notXsYs -> No (\case Refl -> notXsYs Refl)

-- | Non-strict monotonicity of 'listSlack' under 'ListLE'.
listSlackLe ::
    forall {a} {le :: a -> a -> Type}.
    foreach (f :: a -> Nat) ->
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> foreach (y :: a) -> le x y -> LE (f y) (f x)) ->
    foreach (xs :: [a]) ->
    foreach (ys :: [a]) ->
    ListLE le xs ys ->
    LE (listSlack f ys) (listSlack f xs)
listSlackLe f evalF elemLe xs ys leXY = case xs of
    [] -> case ys of
        [] -> LEZero
        _ : _ -> case leXY of {}
    x : xs' -> case ys of
        [] -> case leXY of {}
        y : ys' -> case leXY of
            ListLECons xy xys -> case evalF x of
                Reveal fx Refl ->
                    addLe fx (elemLe x y xy) (listSlackLe f evalF elemLe xs' ys' xys)

-- | Lift a strictly decreasing element slack measure to 'listSlack' on 'ListLE'.
listSlackStrict ::
    forall {a} {le :: a -> a -> Type}.
    foreach (f :: a -> Nat) ->
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> foreach (y :: a) -> le x y -> Dec (x :~: y)) ->
    (foreach (x :: a) -> foreach (y :: a) -> le x y -> LE (f y) (f x)) ->
    (foreach (x :: a) -> foreach (y :: a) -> le x y -> Not (x :~: y) -> LTNat (f y) (f x)) ->
    foreach (xs :: [a]) ->
    foreach (ys :: [a]) ->
    ListLE le xs ys ->
    Not (xs :~: ys) ->
    LTNat (listSlack f ys) (listSlack f xs)
listSlackStrict f evalF decXY elemLe elemLt xs ys leXY neq = case xs of
    [] -> case ys of
        [] -> absurd (neq Refl)
        _ : _ -> case leXY of {}
    x : xs' -> case ys of
        [] -> case leXY of {}
        y : ys' -> case leXY of
            ListLECons xy xys -> case evalF x of
                Reveal fx Refl -> case decXY x y xy of
                    No notXY ->
                        addLtLe
                            fx
                            (elemLt x y xy notXY)
                            (listSlackLe f evalF elemLe xs' ys' xys)
                    Yes Refl ->
                        addLeLt
                            fx
                            (leRefl fx)
                            (listSlackStrict f evalF decXY elemLe elemLt xs' ys' xys (\xsEq -> neq (cong (x :) xsEq)))
