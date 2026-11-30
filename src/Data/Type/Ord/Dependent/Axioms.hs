{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}

{- | Laws of the built-in comparison families 'CmpNat' and 'CmpSymbol'.

GHC's solver proves reflexivity and that 'EQ' means equal operands. This
module proves these two laws with 'Refl'. GHC cannot prove antisymmetry
('cmpNatFlip', 'cmpSymbolFlip') or transitivity ('cmpNatTrans',
'cmpSymbolTrans'). This module postulates them. These four lemmas are the
only axioms in @dependent-base@. Import this module only if you trust them.
See Note [Audited comparison axioms].

The type variables occur only under a type family, so callers give them
with type applications, as in @cmpNatFlip \@a \@b@.
-}
module Data.Type.Ord.Dependent.Axioms (
    cmpNatRefl,
    cmpNatEq,
    cmpNatFlip,
    cmpNatTrans,
    cmpSymbolRefl,
    cmpSymbolEq,
    cmpSymbolFlip,
    cmpSymbolTrans,
) where

import Data.Ord.Dependent (flipOrdering (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.TypeLits (CmpSymbol, Symbol)
import GHC.TypeNats (CmpNat)
import Numeric.Natural (Natural)
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Ordering (..))

{- Note [Audited comparison axioms]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC reduces CmpNat and CmpSymbol with built-in rules in
GHC.Builtin.WiredIn.TypeLits. For CmpNat these are:

  CmpNatRefl  "s `cmp` s --> EQ"
  CmpNatDef   "2 `cmp` 3 --> LT", which is compare on two Natural literals
  CmpNatT3    "s `cmp` t ~ EQ ==> s ~ t"

CmpSymbol has the same three rules. CmpSymbolDef compares two literals with
lexicalCompareFS, a lexicographic comparison of their code points. Both
comparisons are total orders, so antisymmetry and transitivity hold for all
literals. No rule derives them for type variables, and the families have no
equations for an induction. Thus this module postulates them.

Each axiom has the form

  cmpNatFlip Refl = unsafeCoerce (Refl :: o :~: o)

This follows ghc-internal. GHC.Internal.TypeNats.cmpNat compares two runtime
naturals and then gives the proof as unsafeCoerce Refl at CmpNat a b. The
proof is the same at all types, so the cast changes only its type.

Eisenberg's thesis (section 4.4.5) calls a rule that replaces a proof by
unsafeCoerce Refl an "easy, unsound workaround". With it, "the user is
effectively asserting that the proof always terminates". Haskell is a partial
language, so a proof term can diverge, and "we are thus required to run pf to
make sure that it terminates". Thus each axiom matches its premises on Refl
before the cast. A divergent or failing premise then makes the axiom diverge
or fail. It cannot give a false proof. The test suite checks this at -O0 and
at -O2.
-}

{- | 'CmpNat' is reflexive. GHC's built-in rule @CmpNatRefl@ proves this
lemma. It is not an axiom.
-}
cmpNatRefl :: forall (a :: Natural). CmpNat a a :~: EQ
cmpNatRefl = Refl

{- | 'EQ' from 'CmpNat' means equal operands. GHC's built-in rule
@CmpNatT3@ proves this lemma. It is not an axiom.
-}
cmpNatEq :: forall (a :: Natural) (b :: Natural). CmpNat a b :~: EQ -> a :~: b
cmpNatEq Refl = Refl

{- | Audited axiom: antisymmetry of 'CmpNat'. Swapping the operands flips the
result. See Note [Audited comparison axioms].
-}
cmpNatFlip ::
    forall (a :: Natural) (b :: Natural) (o :: Ordering).
    CmpNat a b :~: o -> CmpNat b a :~: flipOrdering o
cmpNatFlip Refl = unsafeCoerce (Refl :: o :~: o)

{- | Audited axiom: transitivity of 'CmpNat' at each result. See
Note [Audited comparison axioms].
-}
cmpNatTrans ::
    forall (a :: Natural) (b :: Natural) (c :: Natural) (o :: Ordering).
    CmpNat a b :~: o -> CmpNat b c :~: o -> CmpNat a c :~: o
cmpNatTrans Refl Refl = unsafeCoerce (Refl :: o :~: o)

{- | 'CmpSymbol' is reflexive. GHC's built-in rule @CmpSymbolRefl@ proves
this lemma. It is not an axiom.
-}
cmpSymbolRefl :: forall (a :: Symbol). CmpSymbol a a :~: EQ
cmpSymbolRefl = Refl

{- | 'EQ' from 'CmpSymbol' means equal operands. GHC's built-in rule
@CmpSymbolT@ proves this lemma. It is not an axiom.
-}
cmpSymbolEq :: forall (a :: Symbol) (b :: Symbol). CmpSymbol a b :~: EQ -> a :~: b
cmpSymbolEq Refl = Refl

{- | Audited axiom: antisymmetry of 'CmpSymbol'. Swapping the operands flips
the result. See Note [Audited comparison axioms].
-}
cmpSymbolFlip ::
    forall (a :: Symbol) (b :: Symbol) (o :: Ordering).
    CmpSymbol a b :~: o -> CmpSymbol b a :~: flipOrdering o
cmpSymbolFlip Refl = unsafeCoerce (Refl :: o :~: o)

{- | Audited axiom: transitivity of 'CmpSymbol' at each result. See
Note [Audited comparison axioms].
-}
cmpSymbolTrans ::
    forall (a :: Symbol) (b :: Symbol) (c :: Symbol) (o :: Ordering).
    CmpSymbol a b :~: o -> CmpSymbol b c :~: o -> CmpSymbol a c :~: o
cmpSymbolTrans Refl Refl = unsafeCoerce (Refl :: o :~: o)
