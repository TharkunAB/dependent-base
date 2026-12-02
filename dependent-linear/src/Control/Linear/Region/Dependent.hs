{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}

{- | Statically scoped linear regions ('Region') with live-handle counts and
conservation-indexed linear resource pools ('Pool').

A 'Region' pairs a Rank-2 skolem scope parameter @s@ with a type-level Peano
counter @open :: Nat@ tracking live handles. 'withRegion' requires the body
to return @Region s Zero@, statically proving that every 'Handle' allocated
in scope @s@ has been released before exit and cannot escape the region.

A 'Pool' tracks both available (@avail :: Nat@) and checked-out
(@inUse :: Nat@) counts over an 'LVec' of linear resources. 'checkoutPool'
statically prevents borrowing from an empty pool, and 'withPool' statically
guarantees every 'Lease' is returned before recovering the full 'LVec'.
-}
module Control.Linear.Region.Dependent (
    -- * Leak-free handle-counted linear regions
    Region,
    Handle,
    withRegion,
    withSubRegion,
    allocHandle,
    readHandle,
    writeHandle,
    modifyHandle,
    swapHandle,
    freeHandle,
    freeHandleDrop,

    -- * Conservation-indexed linear resource pools
    Pool,
    Lease,
    withPool,
    checkoutPool,
    checkinPool,
    useLease,
    peekLease,
) where

import Data.Kind (Type)
import Data.Linear.Dependent (Consumable (..), Movable (..), Ur (..), dup2, lseq)
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Linear.Dependent (LVec (..))
import Prelude ()

{- Note [Static leak freedom via Rank-2 scopes and Peano counters]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Neither 'Region' nor 'Pool' provides a 'Consumable' instance, and their
constructors are module-private. Inside 'withRegion', the continuation must
thread @Region s@ from @Zero@ live handles back to @Zero@ live handles:

- Every 'allocHandle' increments @open@ from @n@ to @Succ n@ and produces a
  linear @Handle s a@ bound to skolem @s@.
- Every 'freeHandle' / 'freeHandleDrop' consumes one @Handle s a@ and
  decrements @Succ n@ back to @n@.
- Because @s@ is universally quantified in 'withRegion', no @Handle s a@ can
  escape inside @Ur r@, and because the return token requires @Region s Zero@,
  zero handles can remain unfreed when the scope closes.

'Pool' applies the same discipline to a fixed-capacity 'LVec': every
'checkoutPool' shifts one unit from @avail@ to @inUse@, and 'withPool'
requires @Pool s cap Zero a@ on exit so every 'Lease' is checked back in.
-}

-- | Linear region token for scope @s@ tracking @open :: Nat@ live handles.
type role Region nominal nominal
data Region (s :: Type) (open :: Nat) where
    UnsafeMkRegion :: Region s open

-- | Linearly owned handle bound to region scope @s@.
type role Handle nominal representational
data Handle (s :: Type) (a :: Type) where
    UnsafeMkHandle :: a %1 -> Handle s a

{- | Run a linear computation in a fresh region scope @s@, statically
requiring all allocated handles to be freed before returning the result.
-}
withRegion ::
    forall r.
    (forall s. Region s Zero %1 -> (Ur r, Region s Zero)) %1 ->
    r
withRegion k =
    case k UnsafeMkRegion of
        (Ur res, UnsafeMkRegion) -> res

-- | Open a nested leak-free sub-region while preserving the outer region token.
withSubRegion ::
    forall s n r.
    Region s n %1 ->
    (forall s'. Region s' Zero %1 -> (Ur r, Region s' Zero)) %1 ->
    (Ur r, Region s n)
withSubRegion outer k =
    case k UnsafeMkRegion of
        (urRes, UnsafeMkRegion) -> (urRes, outer)

-- | Allocate a linear handle in region @s@, incrementing the live-handle count.
allocHandle ::
    forall s n a.
    a %1 ->
    Region s n %1 ->
    (Handle s a, Region s (Succ n))
allocHandle x UnsafeMkRegion = (UnsafeMkHandle x, UnsafeMkRegion)

-- | Read a 'Movable' value from a handle without consuming the handle.
readHandle ::
    forall s a.
    (Movable a) =>
    Handle s a %1 ->
    (Ur a, Handle s a)
readHandle (UnsafeMkHandle x) =
    case dup2 x of
        (x1, x2) -> (move x1, UnsafeMkHandle x2)

-- | Replace a 'Consumable' handle payload, consuming the previous value.
writeHandle ::
    forall s a.
    (Consumable a) =>
    a %1 ->
    Handle s a %1 ->
    Handle s a
writeHandle newVal (UnsafeMkHandle oldVal) =
    lseq oldVal (UnsafeMkHandle newVal)

-- | Transform a linear handle payload in place and return a secondary linear result.
modifyHandle ::
    forall s a b.
    (a %1 -> (b, a)) %1 ->
    Handle s a %1 ->
    (b, Handle s a)
modifyHandle f (UnsafeMkHandle x) =
    case f x of
        (out, x') -> (out, UnsafeMkHandle x')

-- | Swap a linear value into a handle, returning the previous payload.
swapHandle ::
    forall s a.
    a %1 ->
    Handle s a %1 ->
    (a, Handle s a)
swapHandle newVal (UnsafeMkHandle oldVal) = (oldVal, UnsafeMkHandle newVal)

-- | Free a handle in region @s@, decrementing the live-handle count and returning its payload.
freeHandle ::
    forall s n a.
    Handle s a %1 ->
    Region s (Succ n) %1 ->
    (a, Region s n)
freeHandle (UnsafeMkHandle x) UnsafeMkRegion = (x, UnsafeMkRegion)

-- | Free a 'Consumable' handle in region @s@, consuming its payload and decrementing the live count.
freeHandleDrop ::
    forall s n a.
    (Consumable a) =>
    Handle s a %1 ->
    Region s (Succ n) %1 ->
    Region s n
freeHandleDrop (UnsafeMkHandle x) UnsafeMkRegion = lseq x UnsafeMkRegion

{- | Linear resource pool in scope @s@ holding @avail@ available entries and
tracking @inUse@ outstanding leases.
-}
type role Pool nominal nominal nominal representational
data Pool (s :: Type) (avail :: Nat) (inUse :: Nat) (a :: Type) where
    UnsafeMkPool :: LVec avail a %1 -> Pool s avail inUse a

-- | Linearly owned lease checked out from a 'Pool' in scope @s@.
type role Lease nominal representational
data Lease (s :: Type) (a :: Type) where
    UnsafeMkLease :: a %1 -> Lease s a

{- | Create a scoped resource pool from @LVec cap a@, run a linear scope
requiring all leases to be returned (@inUse ~ Zero@), and recover the full @LVec cap a@.
-}
withPool ::
    forall cap a r.
    LVec cap a %1 ->
    (forall s. Pool s cap Zero a %1 -> (Ur r, Pool s cap Zero a)) %1 ->
    (Ur r, LVec cap a)
withPool vec k =
    case k (UnsafeMkPool vec) of
        (urRes, UnsafeMkPool vec') -> (urRes, vec')

-- | Check out one available resource from a non-empty pool, incrementing @inUse@.
checkoutPool ::
    forall s avail inUse a.
    Pool s (Succ avail) inUse a %1 ->
    (Lease s a, Pool s avail (Succ inUse) a)
checkoutPool (UnsafeMkPool (LVCons x xs)) = (UnsafeMkLease x, UnsafeMkPool xs)

-- | Return a checked-out 'Lease' to the pool, restoring @avail@ and decrementing @inUse@.
checkinPool ::
    forall s avail inUse a.
    Lease s a %1 ->
    Pool s avail (Succ inUse) a %1 ->
    Pool s (Succ avail) inUse a
checkinPool (UnsafeMkLease x) (UnsafeMkPool xs) = UnsafeMkPool (LVCons x xs)

-- | Apply a linear operation to a leased resource without releasing the lease.
useLease ::
    forall s a b.
    (a %1 -> (b, a)) %1 ->
    Lease s a %1 ->
    (b, Lease s a)
useLease f (UnsafeMkLease x) =
    case f x of
        (out, x') -> (out, UnsafeMkLease x')

-- | Copy a 'Movable' value out of an active lease while keeping the lease live.
peekLease ::
    forall s a.
    (Movable a) =>
    Lease s a %1 ->
    (Ur a, Lease s a)
peekLease (UnsafeMkLease x) =
    case dup2 x of
        (x1, x2) -> (move x1, UnsafeMkLease x2)
