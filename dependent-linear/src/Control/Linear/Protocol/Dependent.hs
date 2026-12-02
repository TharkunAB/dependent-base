{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE StandaloneDeriving #-}

{- | Indexed linear typestate protocols ('LTrans', 'LinearChannel'), statically
exact linear credit budgets ('Budget'), and linear resource brackets
('linearBracket') built on @linear-base@ and @dependent-base@.
-}
module Control.Linear.Protocol.Dependent (
    -- * Indexed linear state-transitioning computations
    LTrans (..),
    runLTrans,
    lReturn,
    lBind,
    (>>>=),
    lThen,
    (>>>),
    lMapTrans,
    lGetState,
    lPutState,
    lModifyState,

    -- * Statically exact linear credit budget
    Budget,
    withBudget,
    spendOne,
    spendMany,
    splitBudget,
    mergeBudget,
    finishBudget,

    -- * Typestate channel protocol
    ChanState (..),
    LinearChannel,
    withChannel,
    sendChannel,
    ackChannel,
    closeChannel,

    -- * Scoped linear resource bracket
    linearBracket,
) where

import Data.Kind (Type)
import Data.Linear.Dependent (Ur (..))
import Data.Nat.Dependent (Nat (..), plus)
import Prelude (Eq, Maybe (..), Show)

{- Note [Zero-overhead linear typestate and budgets]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Both 'Budget' and 'LinearChannel' enforce protocol invariants statically via
the combination of type-level indices (@Nat@ / @ChanState@) and linear
multiplicity (@%1 ->@), interoperating directly with @linear-base@'s 'Ur' and
linear @(,)@ pairs:

- A @Budget n@ tracks exact remaining credits in its @Nat@ index. Calling
  'spendOne' requires @Budget (Succ n)@, 'splitBudget' partitions
  @Budget (plus k m)@ into two linear tokens that must both be consumed, and
  'finishBudget' accepts only @Budget Zero@. Because @UnsafeMkBudget@ carries
  no fields, the budget compiles away with zero runtime payload.
- A @LinearChannel st a@ moves strictly through @ChanReady -> ChanSent ->
  ChanClosed@, preventing send-after-close, double-close, or unacknowledged
  channel leaks at compile time.
-}

-- | Indexed linear state-transitioning computation from state @f s1@ to @f s2@.
newtype LTrans (f :: k -> Type) (s1 :: k) (s2 :: k) a
    = MkLTrans (f s1 %1 -> (a, f s2))

-- | Run an indexed linear state transition on an initial resource state.
runLTrans :: LTrans f s1 s2 a %1 -> f s1 %1 -> (a, f s2)
runLTrans (MkLTrans step) s1 = step s1

-- | Return a linear value without changing the indexed resource state.
lReturn :: a %1 -> LTrans f s s a
lReturn a = MkLTrans (\s -> (a, s))

-- | Sequence two indexed linear state transitions.
lBind :: LTrans f s1 s2 a %1 -> (a %1 -> LTrans f s2 s3 b) %1 -> LTrans f s1 s3 b
lBind (MkLTrans step1) k =
    MkLTrans
        ( \s1 ->
            case step1 s1 of
                (a, s2) -> runLTrans (k a) s2
        )

-- | Infix operator for 'lBind'.
(>>>=) :: LTrans f s1 s2 a %1 -> (a %1 -> LTrans f s2 s3 b) %1 -> LTrans f s1 s3 b
(>>>=) = lBind

infixl 1 >>>=

-- | Sequence two transitions, discarding a unit result from the first.
lThen :: LTrans f s1 s2 () %1 -> LTrans f s2 s3 b %1 -> LTrans f s1 s3 b
lThen m1 m2 = lBind m1 (\() -> m2)

-- | Infix operator for 'lThen'.
(>>>) :: LTrans f s1 s2 () %1 -> LTrans f s2 s3 b %1 -> LTrans f s1 s3 b
(>>>) = lThen

infixl 1 >>>

-- | Map a linear function over the result of an indexed transition.
lMapTrans :: (a %1 -> b) %1 -> LTrans f s1 s2 a %1 -> LTrans f s1 s2 b
lMapTrans g (MkLTrans step) =
    MkLTrans
        ( \s1 ->
            case step s1 of
                (a, s2) -> (g a, s2)
        )

-- | Inspect the current resource state using a borrowing function.
lGetState :: (f s %1 -> (a, f s)) %1 -> LTrans f s s a
lGetState = MkLTrans

-- | Replace the current resource state while returning the previous state.
lPutState :: f s2 %1 -> LTrans f s1 s2 (f s1)
lPutState s2 = MkLTrans (\s1 -> (s1, s2))

-- | Apply a pure linear state transition returning unit.
lModifyState :: (f s1 %1 -> f s2) %1 -> LTrans f s1 s2 ()
lModifyState tr = MkLTrans (\s1 -> ((), tr s1))

-- | Linear capability token representing exactly @n@ remaining credits.
type role Budget nominal
data Budget (n :: Nat) where
    UnsafeMkBudget :: Budget n

-- | Run a linear scope provisioned with an exact budget of @n@ credits.
withBudget :: foreach (n :: Nat) -> (Budget n %1 -> Ur r) %1 -> r
withBudget _ k = case k UnsafeMkBudget of
    Ur r -> r

-- | Spend exactly one credit from a non-empty budget.
spendOne :: Budget (Succ n) %1 -> Budget n
spendOne UnsafeMkBudget = UnsafeMkBudget

-- | Spend exactly @k@ credits from a budget of @plus k m@ credits.
spendMany :: foreach (k :: Nat) -> Budget (plus k m) %1 -> Budget m
spendMany _ UnsafeMkBudget = UnsafeMkBudget

-- | Partition a budget of @plus k m@ credits into two linear sub-budgets.
splitBudget :: foreach (k :: Nat) -> Budget (plus k m) %1 -> (Budget k, Budget m)
splitBudget _ UnsafeMkBudget = (UnsafeMkBudget, UnsafeMkBudget)

-- | Merge two linear budgets by adding their credit indices.
mergeBudget :: Budget m %1 -> Budget n %1 -> Budget (plus m n)
mergeBudget UnsafeMkBudget UnsafeMkBudget = UnsafeMkBudget

-- | Retire an exhausted budget of zero remaining credits.
finishBudget :: Budget Zero %1 -> ()
finishBudget UnsafeMkBudget = ()

-- | Protocol phases for a single-message linear request/acknowledgement channel.
data ChanState
    = ChanReady
    | ChanSent
    | ChanClosed
    deriving (Eq, Show)

-- | Linear channel handle indexed by its current protocol phase.
type role LinearChannel nominal representational
data LinearChannel (st :: ChanState) a where
    UnsafeMkChannel :: Maybe a -> LinearChannel st a

-- | Open a fresh channel in phase 'ChanReady' and require the scope to close it.
withChannel :: (LinearChannel ChanReady a %1 -> Ur r) %1 -> r
withChannel k = case k (UnsafeMkChannel Nothing) of
    Ur r -> r

-- | Send a payload over a ready channel, advancing its phase to 'ChanSent'.
sendChannel :: a -> LinearChannel ChanReady a %1 -> LinearChannel ChanSent a
sendChannel payload (UnsafeMkChannel _) = UnsafeMkChannel (Just payload)

-- | Acknowledge a sent channel, extracting the payload and closing the channel.
ackChannel :: LinearChannel ChanSent a %1 -> (Ur (Maybe a), LinearChannel ChanClosed a)
ackChannel (UnsafeMkChannel mv) = (Ur mv, UnsafeMkChannel Nothing)

-- | Finalize and consume a closed channel handle.
closeChannel :: LinearChannel ChanClosed a %1 -> ()
closeChannel (UnsafeMkChannel _) = ()

-- | Run a linear state-transitioning action on a resource and guarantee linear cleanup via @release@.
linearBracket ::
    (r2 %1 -> ()) ->
    (r1 %1 -> (Ur a, r2)) %1 ->
    r1 %1 ->
    Ur a
linearBracket release use res0 =
    case use res0 of
        (Ur a, res1) -> case release res1 of
            () -> Ur a
