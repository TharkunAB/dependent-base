{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Size-indexed 2-3 finger trees ('Seq', 'FingerTree') following Hinze and
Paterson, providing O(1) amortized cons/snoc and left/right views, total
head/tail/last/init on non-empty sequences, and O(log n) total bounds-checked
random access via 'Fin'.
-}
module Data.Sequence.Dependent (
    -- * Size witnesses and measured elements
    SNat (..),
    natToSNat,
    sNatToNat,
    sPlus,
    Measured (..),
    Elem (..),
    Node (..),
    Digit (..),
    FingerTree (..),
    Seq,

    -- * Construction and views
    emptySeq,
    singletonSeq,
    lengthSeq,
    consSeq,
    snocSeq,
    appendSeq,
    reverseSeq,
    splitAtSeq,
    splitAtSeqNat,
    takeSeq,
    dropSeq,
    SeqViewL (..),
    SeqViewR (..),
    viewLSeq,
    viewRSeq,
    headSeq,
    tailSeq,
    lastSeq,
    initSeq,

    -- * Indexing, mapping, and conversions
    indexSeq,
    mapSeq,
    toListSeq,
    toVecSeq,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent (cong, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import Prelude (Either (..))

{- Note [Size-indexed 2-3 finger trees]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A 'FingerTree f n' stores @n@ leaves grouped into nested 2-3 'Node' trees
with 1-to-4-element 'Digit' buffers at both ends. Each 'Node' and 'Deep'
node caches its subtree size as an 'SNat' witness, serving two purposes:
  1. Runtime O(1) size queries and O(log n) bounds-checked 'indexSeq'.
  2. Structural proofs of 'plus' associativity and right identity during
     digit splits and merges, without requiring @foreach@ fields inside
     existential GADT constructors.
-}

-- | Structural singleton witness for a Peano 'Nat' size.
data SNat (n :: Nat) where
    SZero :: SNat Zero
    SSucc :: forall {n :: Nat}. !(SNat n) -> SNat (Succ n)

-- | Convert a runtime Peano 'Nat' to a structural size witness 'SNat'.
natToSNat :: foreach (n :: Nat) -> SNat n
natToSNat Zero = SZero
natToSNat (Succ n) = SSucc (natToSNat n)

-- | Convert a size witness 'SNat' to a runtime 'Nat'.
sNatToNat :: forall {n :: Nat}. SNat n -> Nat
sNatToNat SZero = Zero
sNatToNat (SSucc n) = Succ (sNatToNat n)

-- | Add two size witnesses.
sPlus :: forall {m :: Nat} {n :: Nat}. SNat m -> SNat n -> SNat (plus m n)
sPlus SZero n = n
sPlus (SSucc m) n = SSucc (sPlus m n)

sPlusZero :: forall {m :: Nat}. SNat m -> plus m Zero :~: m
sPlusZero SZero = Refl
sPlusZero (SSucc m) = cong Succ (sPlusZero m)

sPlusSucc :: forall {m :: Nat} {n :: Nat}. SNat m -> SNat n -> plus m (Succ n) :~: Succ (plus m n)
sPlusSucc SZero _ = Refl
sPlusSucc (SSucc m) n = cong Succ (sPlusSucc m n)

sPlusComm :: forall {m :: Nat} {n :: Nat}. SNat m -> SNat n -> plus m n :~: plus n m
sPlusComm SZero n = sym (sPlusZero n)
sPlusComm (SSucc m) n = trans (cong Succ (sPlusComm m n)) (sym (sPlusSucc n m))

sPlusAssoc ::
    forall {a :: Nat} {b :: Nat} {c :: Nat}.
    SNat a ->
    SNat b ->
    SNat c ->
    plus (plus a b) c :~: plus a (plus b c)
sPlusAssoc SZero _ _ = Refl
sPlusAssoc (SSucc a) b c = cong Succ (sPlusAssoc a b c)

congPlusL :: forall {a :: Nat} {b :: Nat} {c :: Nat}. SNat a -> b :~: c -> plus a b :~: plus a c
congPlusL _ Refl = Refl

congPlusR :: forall {a :: Nat} {b :: Nat} {c :: Nat}. SNat c -> a :~: b -> plus a c :~: plus b c
congPlusR _ Refl = Refl

snocRightEq ::
    forall {l :: Nat} {m :: Nat} {x :: Nat} {y :: Nat}.
    SNat l ->
    SNat m ->
    SNat x ->
    SNat y ->
    plus l (plus m (plus x y)) :~: plus (plus l (plus m x)) y
snocRightEq sl sm sx sy =
    trans
        (sym (sPlusAssoc sl sm (sPlus sx sy)))
        ( trans
            (sym (sPlusAssoc (sPlus sl sm) sx sy))
            (congPlusR sy (sPlusAssoc sl sm sx))
        )

-- | Size-indexed containers that report their cached 'SNat' measure in O(1).
class Measured (f :: Nat -> Type) where
    measure :: forall {n :: Nat}. f n -> SNat n

-- | Single leaf element of size @Succ Zero@.
data Elem (a :: Type) (n :: Nat) where
    MkElem :: a -> Elem a (Succ Zero)

instance Measured (Elem a) where
    measure (MkElem _) = SSucc SZero

-- | Internal 2-3 node caching its total leaf count.
data Node (f :: Nat -> Type) (n :: Nat) where
    Node2 ::
        forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}.
        !(SNat (plus a b)) ->
        !(f a) ->
        !(f b) ->
        Node f (plus a b)
    Node3 ::
        forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat}.
        !(SNat (plus a (plus b c))) ->
        !(f a) ->
        !(f b) ->
        !(f c) ->
        Node f (plus a (plus b c))

node2 ::
    forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}.
    (Measured f) =>
    f a ->
    f b ->
    Node f (plus a b)
node2 x y = Node2 (sPlus (measure x) (measure y)) x y

node3 ::
    forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat}.
    (Measured f) =>
    f a ->
    f b ->
    f c ->
    Node f (plus a (plus b c))
node3 x y z = Node3 (sPlus (measure x) (sPlus (measure y) (measure z))) x y z

instance Measured (Node f) where
    measure (Node2 s _ _) = s
    measure (Node3 s _ _ _) = s

-- | Buffer of one to four elements at the prefix or suffix of a finger tree.
data Digit (f :: Nat -> Type) (n :: Nat) where
    One :: forall {f :: Nat -> Type} {a :: Nat}. !(f a) -> Digit f a
    Two :: forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}. !(f a) -> !(f b) -> Digit f (plus a b)
    Three ::
        forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat}.
        !(f a) ->
        !(f b) ->
        !(f c) ->
        Digit f (plus a (plus b c))
    Four ::
        forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat} {d :: Nat}.
        !(f a) ->
        !(f b) ->
        !(f c) ->
        !(f d) ->
        Digit f (plus a (plus b (plus c d)))

instance (Measured f) => Measured (Digit f) where
    measure (One a) = measure a
    measure (Two a b) = sPlus (measure a) (measure b)
    measure (Three a b c) = sPlus (measure a) (sPlus (measure b) (measure c))
    measure (Four a b c d) = sPlus (measure a) (sPlus (measure b) (sPlus (measure c) (measure d)))

-- | Size-indexed 2-3 finger tree storing @n@ leaves.
data FingerTree (f :: Nat -> Type) (n :: Nat) where
    Empty :: FingerTree f Zero
    Single :: forall {f :: Nat -> Type} {n :: Nat}. !(f n) -> FingerTree f n
    Deep ::
        forall {f :: Nat -> Type} {l :: Nat} {m :: Nat} {r :: Nat}.
        !(SNat (plus l (plus m r))) ->
        !(Digit f l) ->
        !(FingerTree (Node f) m) ->
        !(Digit f r) ->
        FingerTree f (plus l (plus m r))

deep ::
    forall {f :: Nat -> Type} {l :: Nat} {m :: Nat} {r :: Nat}.
    (Measured f) =>
    Digit f l ->
    FingerTree (Node f) m ->
    Digit f r ->
    FingerTree f (plus l (plus m r))
deep pr m sf = Deep (sPlus (measure pr) (sPlus (measure m) (measure sf))) pr m sf

instance (Measured f) => Measured (FingerTree f) where
    measure Empty = SZero
    measure (Single x) = measure x
    measure (Deep s _ _ _) = s

-- | Size-indexed finite sequence backed by a 2-3 finger tree.
type Seq (n :: Nat) (a :: Type) = FingerTree (Elem a) n

-- | Transport a 'FingerTree' along a size equality.
castFT :: forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}. m :~: n -> FingerTree f m -> FingerTree f n
castFT Refl t = t

-- | Prepend an element of size @k@ to a 'FingerTree' of size @n@ in O(1) amortized time.
consFT ::
    forall {f :: Nat -> Type} {k :: Nat} {n :: Nat}.
    (Measured f) =>
    f k ->
    FingerTree f n ->
    FingerTree f (plus k n)
consFT a Empty = castFT (sym (sPlusZero (measure a))) (Single a)
consFT a (Single b) = deep (One a) Empty (One b)
consFT a (Deep _ pr m sf) =
    let smr = sPlus (measure m) (measure sf)
     in case pr of
            One b ->
                castFT
                    (sPlusAssoc (measure a) (measure b) smr)
                    (deep (Two a b) m sf)
            Two b c ->
                castFT
                    (sPlusAssoc (measure a) (sPlus (measure b) (measure c)) smr)
                    (deep (Three a b c) m sf)
            Three b c d ->
                castFT
                    (sPlusAssoc (measure a) (sPlus (measure b) (sPlus (measure c) (measure d))) smr)
                    (deep (Four a b c d) m sf)
            Four b c d e ->
                let n3 = node3 c d e
                    s3 = measure n3
                    eq1 = sPlusAssoc (measure a) (measure b) (sPlus (sPlus s3 (measure m)) (measure sf))
                    eq2 = congPlusL (measure a) (congPlusL (measure b) (sPlusAssoc s3 (measure m) (measure sf)))
                    eq3 = congPlusL (measure a) (sym (sPlusAssoc (measure b) s3 smr))
                 in castFT
                        (trans eq1 (trans eq2 eq3))
                        (deep (Two a b) (consFT n3 m) sf)

-- | Append an element of size @k@ to a 'FingerTree' of size @n@ in O(1) amortized time.
snocFT ::
    forall {f :: Nat -> Type} {n :: Nat} {k :: Nat}.
    (Measured f) =>
    FingerTree f n ->
    f k ->
    FingerTree f (plus n k)
snocFT Empty a = Single a
snocFT (Single b) a = deep (One b) Empty (One a)
snocFT (Deep _ pr m sf) a =
    let spr = measure pr
        sm = measure m
     in case sf of
            One b ->
                castFT (snocRightEq spr sm (measure b) (measure a)) (deep pr m (Two b a))
            Two b c ->
                let sbc = sPlus (measure b) (measure c)
                    eqDigit = sym (sPlusAssoc (measure b) (measure c) (measure a))
                 in castFT
                        (trans (congPlusL spr (congPlusL sm eqDigit)) (snocRightEq spr sm sbc (measure a)))
                        (deep pr m (Three b c a))
            Three b c d ->
                let scd = sPlus (measure c) (measure d)
                    sbcd = sPlus (measure b) scd
                    eqDigit =
                        trans
                            (congPlusL (measure b) (sym (sPlusAssoc (measure c) (measure d) (measure a))))
                            (sym (sPlusAssoc (measure b) scd (measure a)))
                 in castFT
                        (trans (congPlusL spr (congPlusL sm eqDigit)) (snocRightEq spr sm sbcd (measure a)))
                        (deep pr m (Four b c d a))
            Four b c d e ->
                let n3 = node3 b c d
                    s3 = measure n3
                    se = measure e
                    sa = measure a
                    eqA = sPlusAssoc sm s3 (sPlus se sa)
                    eqB = congPlusL sm (sym (sPlusAssoc s3 se sa))
                    eqC = congPlusL spr (trans eqA eqB)
                    eqNode =
                        trans
                            (sPlusAssoc (measure b) (sPlus (measure c) (measure d)) se)
                            (congPlusL (measure b) (sPlusAssoc (measure c) (measure d) se))
                    eqFin =
                        trans
                            eqC
                            ( trans
                                (snocRightEq spr sm (sPlus s3 se) sa)
                                (congPlusR sa (congPlusL spr (congPlusL sm eqNode)))
                            )
                 in castFT eqFin (deep pr (snocFT m n3) (Two e a))

-- | Size-indexed list of middle elements carried during O(log(min(m, n))) concatenation.
data MidList (f :: Nat -> Type) (n :: Nat) where
    MNil :: MidList f Zero
    MCons :: forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}. f a -> MidList f b -> MidList f (plus a b)

instance (Measured f) => Measured (MidList f) where
    measure MNil = SZero
    measure (MCons x xs) = sPlus (measure x) (measure xs)

castMid :: forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}. m :~: n -> MidList f m -> MidList f n
castMid Refl xs = xs

catMid ::
    forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (Measured f) =>
    MidList f m ->
    MidList f n ->
    MidList f (plus m n)
catMid MNil ys = ys
catMid (MCons x xs) ys =
    castMid (sym (sPlusAssoc (measure x) (measure xs) (measure ys))) (MCons x (catMid xs ys))

prependMid ::
    forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (Measured f) =>
    MidList f m ->
    FingerTree f n ->
    FingerTree f (plus m n)
prependMid MNil t = t
prependMid (MCons x xs) t =
    castFT (sym (sPlusAssoc (measure x) (measure xs) (measure t))) (consFT x (prependMid xs t))

appendMid ::
    forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (Measured f) =>
    FingerTree f m ->
    MidList f n ->
    FingerTree f (plus m n)
appendMid t MNil = castFT (sym (sPlusZero (measure t))) t
appendMid t (MCons x xs) =
    castFT (sPlusAssoc (measure t) (measure x) (measure xs)) (appendMid (snocFT t x) xs)

-- | Group a non-empty list of at least two elements into 2-3 'Node's while preserving exact total size.
nodesMid ::
    forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {r :: Nat}.
    (Measured f) =>
    f a ->
    f b ->
    MidList f r ->
    MidList (Node f) (plus a (plus b r))
nodesMid a b MNil =
    castMid
        (trans (sPlusZero (sPlus (measure a) (measure b))) (congPlusL (measure a) (sym (sPlusZero (measure b)))))
        (MCons (node2 a b) MNil)
nodesMid a b (MCons c MNil) =
    castMid
        ( trans
            (sPlusZero (sPlus (measure a) (sPlus (measure b) (measure c))))
            (congPlusL (measure a) (congPlusL (measure b) (sym (sPlusZero (measure c)))))
        )
        (MCons (node3 a b c) MNil)
nodesMid a b (MCons c (MCons d MNil)) =
    let n1 = node2 a b
        n2 = node2 c d
        eq1 = congPlusL (measure n1) (sPlusZero (measure n2))
        eq2 = sPlusAssoc (measure a) (measure b) (sPlus (measure c) (measure d))
        eq3 = congPlusL (measure a) (congPlusL (measure b) (congPlusL (measure c) (sym (sPlusZero (measure d)))))
     in castMid (trans eq1 (trans eq2 eq3)) (MCons n1 (MCons n2 MNil))
nodesMid a b (MCons c (MCons d (MCons e rest))) =
    let n3 = node3 a b c
        sRest = sPlus (measure d) (sPlus (measure e) (measure rest))
        eq1 = sPlusAssoc (measure a) (sPlus (measure b) (measure c)) sRest
        eq2 = congPlusL (measure a) (sPlusAssoc (measure b) (measure c) sRest)
     in castMid (trans eq1 eq2) (MCons n3 (nodesMid d e rest))

-- | Non-empty middle element buffer (at least 1 element).
data Mid1 (f :: Nat -> Type) (n :: Nat) where
    MkMid1 :: forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}. f a -> MidList f b -> Mid1 f (plus a b)

digitToMid1 :: forall {f :: Nat -> Type} {n :: Nat}. (Measured f) => Digit f n -> Mid1 f n
digitToMid1 (One a) = case sPlusZero (measure a) of
    Refl -> MkMid1 a MNil
digitToMid1 (Two a b) = case sPlusZero (measure b) of
    Refl -> MkMid1 a (MCons b MNil)
digitToMid1 (Three a b c) = case sPlusZero (measure c) of
    Refl -> MkMid1 a (MCons b (MCons c MNil))
digitToMid1 (Four a b c d) = case sPlusZero (measure d) of
    Refl -> MkMid1 a (MCons b (MCons c (MCons d MNil)))

catMidToMid1 ::
    forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (Measured f) =>
    MidList f m ->
    Mid1 f n ->
    Mid1 f (plus m n)
catMidToMid1 MNil ys = ys
catMidToMid1 (MCons x xs) (MkMid1 y ys) =
    case sPlusAssoc (measure x) (measure xs) (sPlus (measure y) (measure ys)) of
        Refl -> MkMid1 x (catMid xs (MCons y ys))

-- | Build the middle 2-3 node buffer from @sf1 ++ ts ++ pr2@ (statically >= 2 elements).
mergeMiddle ::
    forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat}.
    (Measured f) =>
    Digit f a ->
    MidList f b ->
    Digit f c ->
    MidList (Node f) (plus a (plus b c))
mergeMiddle sf1 ts pr2 = case digitToMid1 sf1 of
    MkMid1 x xs -> case catMidToMid1 xs (catMidToMid1 ts (digitToMid1 pr2)) of
        MkMid1 y rest ->
            castMid
                (sym (sPlusAssoc (measure x) (measure xs) (sPlus (measure ts) (measure pr2))))
                (nodesMid x y rest)

-- | Associativity transport for the 'Deep'-'Deep' case of 'app3'.
app3DeepEq ::
    forall {p1 :: Nat} {m1 :: Nat} {s1 :: Nat} {t :: Nat} {p2 :: Nat} {m2 :: Nat} {s2 :: Nat}.
    SNat p1 ->
    SNat m1 ->
    SNat s1 ->
    SNat t ->
    SNat p2 ->
    SNat m2 ->
    SNat s2 ->
    plus p1 (plus (plus m1 (plus (plus s1 (plus t p2)) m2)) s2)
        :~: plus (plus p1 (plus m1 s1)) (plus t (plus p2 (plus m2 s2)))
app3DeepEq sp1 sm1 ss1 st sp2 sm2 ss2 =
    let smid = sPlus ss1 (sPlus st sp2)
        sr2 = sPlus sp2 (sPlus sm2 ss2)
        str2 = sPlus st sr2
        eq3 = sPlusAssoc sm1 (sPlus smid sm2) ss2
        eq4 = congPlusL sm1 (sPlusAssoc smid sm2 ss2)
        eq5 = congPlusL sm1 (sPlusAssoc ss1 (sPlus st sp2) (sPlus sm2 ss2))
        eq6 = congPlusL sm1 (congPlusL ss1 (sPlusAssoc st sp2 (sPlus sm2 ss2)))
        eq7 = sym (sPlusAssoc sm1 ss1 str2)
        eqMid = trans eq3 (trans eq4 (trans eq5 (trans eq6 eq7)))
     in trans
            (congPlusL sp1 eqMid)
            (sym (sPlusAssoc sp1 (sPlus sm1 ss1) str2))

-- | Hinze-Paterson O(log(min(l, r))) three-way finger-tree concatenation.
app3 ::
    forall {f :: Nat -> Type} {l :: Nat} {m :: Nat} {r :: Nat}.
    (Measured f) =>
    FingerTree f l ->
    MidList f m ->
    FingerTree f r ->
    FingerTree f (plus l (plus m r))
app3 Empty ts xs = prependMid ts xs
app3 xs ts Empty =
    castFT
        (congPlusL (measure xs) (sym (sPlusZero (measure ts))))
        (appendMid xs ts)
app3 (Single x) ts xs = consFT x (prependMid ts xs)
app3 xs ts (Single x) =
    castFT
        (sPlusAssoc (measure xs) (measure ts) (measure x))
        (snocFT (appendMid xs ts) x)
app3 (Deep _ pr1 m1 sf1) ts (Deep _ pr2 m2 sf2) =
    let midNodes = mergeMiddle sf1 ts pr2
        mMerged = app3 m1 midNodes m2
        eq =
            app3DeepEq
                (measure pr1)
                (measure m1)
                (measure sf1)
                (measure ts)
                (measure pr2)
                (measure m2)
                (measure sf2)
     in castFT eq (deep pr1 mMerged sf2)

castNode :: forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}. m :~: n -> Node f m -> Node f n
castNode Refl x = x

castDigit :: forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}. m :~: n -> Digit f m -> Digit f n
castDigit Refl x = x

rev3Eq ::
    forall {a :: Nat} {b :: Nat} {c :: Nat}.
    SNat a ->
    SNat b ->
    SNat c ->
    plus c (plus b a) :~: plus a (plus b c)
rev3Eq sa sb sc =
    trans
        (sPlusComm sc (sPlus sb sa))
        ( trans
            (congPlusR sc (sPlusComm sb sa))
            (sPlusAssoc sa sb sc)
        )

rev4Eq ::
    forall {a :: Nat} {b :: Nat} {c :: Nat} {d :: Nat}.
    SNat a ->
    SNat b ->
    SNat c ->
    SNat d ->
    plus d (plus c (plus b a)) :~: plus a (plus b (plus c d))
rev4Eq sa sb sc sd =
    trans
        (sPlusComm sd (sPlus sc (sPlus sb sa)))
        ( trans
            (congPlusR sd (rev3Eq sa sb sc))
            ( trans
                (sPlusAssoc sa (sPlus sb sc) sd)
                (congPlusL sa (sPlusAssoc sb sc sd))
            )
        )

revNode ::
    forall {f :: Nat -> Type} {n :: Nat}.
    (Measured f) =>
    (forall {k :: Nat}. f k -> f k) ->
    Node f n ->
    Node f n
revNode rev (Node2 _ a b) =
    castNode (sPlusComm (measure b) (measure a)) (node2 (rev b) (rev a))
revNode rev (Node3 _ a b c) =
    castNode (rev3Eq (measure a) (measure b) (measure c)) (node3 (rev c) (rev b) (rev a))

revDigit ::
    forall {f :: Nat -> Type} {n :: Nat}.
    (Measured f) =>
    (forall {k :: Nat}. f k -> f k) ->
    Digit f n ->
    Digit f n
revDigit rev (One a) = One (rev a)
revDigit rev (Two a b) = castDigit (sPlusComm (measure b) (measure a)) (Two (rev b) (rev a))
revDigit rev (Three a b c) =
    castDigit (rev3Eq (measure a) (measure b) (measure c)) (Three (rev c) (rev b) (rev a))
revDigit rev (Four a b c d) =
    castDigit
        (rev4Eq (measure a) (measure b) (measure c) (measure d))
        (Four (rev d) (rev c) (rev b) (rev a))

revFT ::
    forall {f :: Nat -> Type} {n :: Nat}.
    (Measured f) =>
    (forall {k :: Nat}. f k -> f k) ->
    FingerTree f n ->
    FingerTree f n
revFT _ Empty = Empty
revFT rev (Single x) = Single (rev x)
revFT rev (Deep _ pr m sf) =
    castFT
        (rev3Eq (measure pr) (measure m) (measure sf))
        (deep (revDigit rev sf) (revFT (revNode rev) m) (revDigit rev pr))

-- | Concatenate two size-indexed sequences in O(log(min(m, n))) time.
appendSeq :: forall {m :: Nat} {n :: Nat} {a}. Seq m a -> Seq n a -> Seq (plus m n) a
appendSeq xs ys = app3 xs MNil ys

-- | Reverse a size-indexed sequence while preserving its exact length @n@.
reverseSeq :: forall {n :: Nat} {a}. Seq n a -> Seq n a
reverseSeq = revFT (\x -> x)

-- | Split a sequence of size @plus m n@ into a prefix of size @m@ and suffix of size @n@.
splitAtSeq :: forall {m :: Nat} {n :: Nat} {a}. SNat m -> Seq (plus m n) a -> (Seq m a, Seq n a)
splitAtSeq SZero s = (Empty, s)
splitAtSeq (SSucc m') s = case viewLSeq s of
    SeqConsL x rest -> case splitAtSeq m' rest of
        (l, r) -> (consSeq x l, r)

-- | Split a sequence at a runtime Peano index @m@.
splitAtSeqNat :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Seq (plus m n) a -> (Seq m a, Seq n a)
splitAtSeqNat m s = splitAtSeq (natToSNat m) s

-- | Take the first @m@ elements of a sequence of size @plus m n@.
takeSeq :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Seq (plus m n) a -> Seq m a
takeSeq m s = case splitAtSeqNat m s :: (Seq m a, Seq n a) of
    (l, _) -> l

-- | Drop the first @m@ elements of a sequence of size @plus m n@.
dropSeq :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Seq (plus m n) a -> Seq n a
dropSeq m s = case splitAtSeqNat m s :: (Seq m a, Seq n a) of
    (_, r) -> r

-- | Left view of a generic 'FingerTree'.
data ViewL (f :: Nat -> Type) (n :: Nat) where
    EmptyL :: ViewL f Zero
    ConsL :: forall {f :: Nat -> Type} {k :: Nat} {m :: Nat}. f k -> FingerTree f m -> ViewL f (plus k m)

nodeToDigit :: forall {f :: Nat -> Type} {n :: Nat}. Node f n -> Digit f n
nodeToDigit (Node2 _ a b) = Two a b
nodeToDigit (Node3 _ a b c) = Three a b c

-- | Decompose a 'FingerTree' from the left in O(1) amortized time.
viewLFT :: forall {f :: Nat -> Type} {n :: Nat}. (Measured f) => FingerTree f n -> ViewL f n
viewLFT Empty = EmptyL
viewLFT (Single a) = case sPlusZero (measure a) of
    Refl -> ConsL a Empty
viewLFT (Deep _ pr m sf) =
    let smr = sPlus (measure m) (measure sf)
     in case pr of
            One a -> ConsL a (deepL m sf)
            Two a b -> case sPlusAssoc (measure a) (measure b) smr of
                Refl -> ConsL a (deep (One b) m sf)
            Three a b c -> case sPlusAssoc (measure a) (sPlus (measure b) (measure c)) smr of
                Refl -> ConsL a (deep (Two b c) m sf)
            Four a b c d ->
                let sbcd = sPlus (measure b) (sPlus (measure c) (measure d))
                 in case sPlusAssoc (measure a) sbcd smr of
                        Refl -> ConsL a (deep (Three b c d) m sf)

deepL ::
    forall {f :: Nat -> Type} {m :: Nat} {r :: Nat}.
    (Measured f) =>
    FingerTree (Node f) m ->
    Digit f r ->
    FingerTree f (plus m r)
deepL m sf = case viewLFT m of
    EmptyL -> digitToFT sf
    ConsL n m' -> case sPlusAssoc (measure n) (measure m') (measure sf) of
        Refl -> deep (nodeToDigit n) m' sf

digitToFT :: forall {f :: Nat -> Type} {n :: Nat}. (Measured f) => Digit f n -> FingerTree f n
digitToFT (One a) = Single a
digitToFT (Two a b) = deep (One a) Empty (One b)
digitToFT (Three a b c) = case sPlusAssoc (measure a) (measure b) (measure c) of
    Refl -> deep (Two a b) Empty (One c)
digitToFT (Four a b c d) = case sPlusAssoc (measure a) (measure b) (sPlus (measure c) (measure d)) of
    Refl -> deep (Two a b) Empty (Two c d)

-- | Right view of a generic 'FingerTree'.
data ViewR (f :: Nat -> Type) (n :: Nat) where
    EmptyR :: ViewR f Zero
    SnocR :: forall {f :: Nat -> Type} {m :: Nat} {k :: Nat}. FingerTree f m -> f k -> ViewR f (plus m k)

-- | Decompose a 'FingerTree' from the right in O(1) amortized time.
viewRFT :: forall {f :: Nat -> Type} {n :: Nat}. (Measured f) => FingerTree f n -> ViewR f n
viewRFT Empty = EmptyR
viewRFT (Single a) = SnocR Empty a
viewRFT (Deep _ pr m sf) =
    let spr = measure pr
        sm = measure m
     in case sf of
            One a -> case sPlusAssoc spr sm (measure a) of
                Refl -> SnocR (deepR pr m) a
            Two a b -> case snocRightEq spr sm (measure a) (measure b) of
                Refl -> SnocR (deep pr m (One a)) b
            Three a b c ->
                let sab = sPlus (measure a) (measure b)
                    eqDigit = sym (sPlusAssoc (measure a) (measure b) (measure c))
                 in case trans (congPlusL spr (congPlusL sm eqDigit)) (snocRightEq spr sm sab (measure c)) of
                        Refl -> SnocR (deep pr m (Two a b)) c
            Four a b c d ->
                let sbc = sPlus (measure b) (measure c)
                    sabc = sPlus (measure a) sbc
                    eqDigit =
                        trans
                            (congPlusL (measure a) (sym (sPlusAssoc (measure b) (measure c) (measure d))))
                            (sym (sPlusAssoc (measure a) sbc (measure d)))
                 in case trans (congPlusL spr (congPlusL sm eqDigit)) (snocRightEq spr sm sabc (measure d)) of
                        Refl -> SnocR (deep pr m (Three a b c)) d

deepR ::
    forall {f :: Nat -> Type} {l :: Nat} {m :: Nat}.
    (Measured f) =>
    Digit f l ->
    FingerTree (Node f) m ->
    FingerTree f (plus l m)
deepR pr m = case viewRFT m of
    EmptyR -> case sPlusZero (measure pr) of
        Refl -> digitToFT pr
    SnocR m' n -> deep pr m' (nodeToDigit n)

-- | Split a 'Fin (plus m n)' into either a left 'Fin m' or a right 'Fin n'.
splitFin :: forall {m :: Nat} {n :: Nat}. SNat m -> Fin (plus m n) -> Either (Fin m) (Fin n)
splitFin SZero i = Right i
splitFin (SSucc _) FZ = Left FZ
splitFin (SSucc m) (FS i) = case splitFin m i of
    Left j -> Left (FS j)
    Right j -> Right j

indexDigit ::
    forall {f :: Nat -> Type} {n :: Nat} {a}.
    (Measured f) =>
    (forall {k :: Nat}. Fin k -> f k -> a) ->
    Fin n ->
    Digit f n ->
    a
indexDigit idx i (One x) = idx i x
indexDigit idx i (Two x y) = case splitFin (measure x) i of
    Left j -> idx j x
    Right j -> idx j y
indexDigit idx i (Three x y z) = case splitFin (measure x) i of
    Left j -> idx j x
    Right j -> case splitFin (measure y) j of
        Left k -> idx k y
        Right k -> idx k z
indexDigit idx i (Four w x y z) = case splitFin (measure w) i of
    Left j -> idx j w
    Right j -> case splitFin (measure x) j of
        Left k -> idx k x
        Right k -> case splitFin (measure y) k of
            Left l -> idx l y
            Right l -> idx l z

indexNode ::
    forall {f :: Nat -> Type} {n :: Nat} {a}.
    (Measured f) =>
    (forall {k :: Nat}. Fin k -> f k -> a) ->
    Fin n ->
    Node f n ->
    a
indexNode idx i (Node2 _ x y) = case splitFin (measure x) i of
    Left j -> idx j x
    Right j -> idx j y
indexNode idx i (Node3 _ x y z) = case splitFin (measure x) i of
    Left j -> idx j x
    Right j -> case splitFin (measure y) j of
        Left k -> idx k y
        Right k -> idx k z

indexFT ::
    forall {f :: Nat -> Type} {n :: Nat} {a}.
    (Measured f) =>
    (forall {k :: Nat}. Fin k -> f k -> a) ->
    Fin n ->
    FingerTree f n ->
    a
indexFT _ i Empty = case i of {}
indexFT idx i (Single x) = idx i x
indexFT idx i (Deep _ pr m sf) = case splitFin (measure pr) i of
    Left j -> indexDigit idx j pr
    Right j -> case splitFin (measure m) j of
        Left k -> indexFT (indexNode idx) k m
        Right k -> indexDigit idx k sf

mapNode ::
    forall {f :: Nat -> Type} {g :: Nat -> Type} {n :: Nat}.
    (forall {k :: Nat}. f k -> g k) ->
    Node f n ->
    Node g n
mapNode h (Node2 s x y) = Node2 s (h x) (h y)
mapNode h (Node3 s x y z) = Node3 s (h x) (h y) (h z)

mapDigit ::
    forall {f :: Nat -> Type} {g :: Nat -> Type} {n :: Nat}.
    (forall {k :: Nat}. f k -> g k) ->
    Digit f n ->
    Digit g n
mapDigit h (One a) = One (h a)
mapDigit h (Two a b) = Two (h a) (h b)
mapDigit h (Three a b c) = Three (h a) (h b) (h c)
mapDigit h (Four a b c d) = Four (h a) (h b) (h c) (h d)

mapFT ::
    forall {f :: Nat -> Type} {g :: Nat -> Type} {n :: Nat}.
    (forall {k :: Nat}. f k -> g k) ->
    FingerTree f n ->
    FingerTree g n
mapFT _ Empty = Empty
mapFT h (Single x) = Single (h x)
mapFT h (Deep s pr m sf) = Deep s (mapDigit h pr) (mapFT (mapNode h) m) (mapDigit h sf)

-- | The empty sequence of size 'Zero'.
emptySeq :: forall a. Seq Zero a
emptySeq = Empty

-- | Construct a singleton sequence of size @Succ Zero@.
singletonSeq :: forall a. a -> Seq (Succ Zero) a
singletonSeq x = Single (MkElem x)

-- | Read the cached length of a sequence in O(1).
lengthSeq :: forall {n :: Nat} {a}. Seq n a -> Nat
lengthSeq s = sNatToNat (measure s)

-- | Prepend an element to a sequence in O(1) amortized time.
consSeq :: forall {n :: Nat} {a}. a -> Seq n a -> Seq (Succ n) a
consSeq x s = consFT (MkElem x) s

-- | Append an element to a sequence in O(1) amortized time.
snocSeq :: forall {n :: Nat} {a}. Seq n a -> a -> Seq (Succ n) a
snocSeq s x =
    case trans (sPlusSucc (measure s) SZero) (cong Succ (sPlusZero (measure s))) of
        Refl -> snocFT s (MkElem x)

-- | Left view of a size-indexed sequence.
data SeqViewL (n :: Nat) (a :: Type) where
    SeqEmptyL :: SeqViewL Zero a
    SeqConsL :: forall {n :: Nat} {a}. a -> Seq n a -> SeqViewL (Succ n) a

-- | Right view of a size-indexed sequence.
data SeqViewR (n :: Nat) (a :: Type) where
    SeqEmptyR :: SeqViewR Zero a
    SeqSnocR :: forall {n :: Nat} {a}. Seq n a -> a -> SeqViewR (Succ n) a

-- | Inspect the left end of a sequence in O(1) amortized time.
viewLSeq :: forall {n :: Nat} {a}. Seq n a -> SeqViewL n a
viewLSeq s = case viewLFT s of
    EmptyL -> SeqEmptyL
    ConsL (MkElem x) rest -> SeqConsL x rest

-- | Inspect the right end of a sequence in O(1) amortized time.
viewRSeq :: forall {n :: Nat} {a}. Seq n a -> SeqViewR n a
viewRSeq s = case viewRFT s of
    EmptyR -> SeqEmptyR
    SnocR rest (MkElem x) ->
        case trans (sPlusSucc (measure rest) SZero) (cong Succ (sPlusZero (measure rest))) of
            Refl -> SeqSnocR rest x

-- | Total first element of a non-empty sequence in O(1) amortized time.
headSeq :: forall {n :: Nat} {a}. Seq (Succ n) a -> a
headSeq s = case viewLSeq s of
    SeqConsL x _ -> x

-- | Total tail of a non-empty sequence in O(1) amortized time.
tailSeq :: forall {n :: Nat} {a}. Seq (Succ n) a -> Seq n a
tailSeq s = case viewLSeq s of
    SeqConsL _ rest -> rest

-- | Total last element of a non-empty sequence in O(1) amortized time.
lastSeq :: forall {n :: Nat} {a}. Seq (Succ n) a -> a
lastSeq s = case viewRSeq s of
    SeqSnocR _ x -> x

-- | Total initial prefix of a non-empty sequence in O(1) amortized time.
initSeq :: forall {n :: Nat} {a}. Seq (Succ n) a -> Seq n a
initSeq s = case viewRSeq s of
    SeqSnocR rest _ -> rest

-- | Total O(log n) bounds-checked random access using 'Fin n'.
indexSeq :: forall {n :: Nat} {a}. Fin n -> Seq n a -> a
indexSeq i s = indexFT (\j (MkElem x) -> case j of FZ -> x; FS z -> case z of {}) i s

-- | Map a function over a sequence while preserving its exact size @n@.
mapSeq :: forall {n :: Nat} {a} {b}. (a -> b) -> Seq n a -> Seq n b
mapSeq f s = mapFT (\(MkElem x) -> MkElem (f x)) s

-- | Convert a sequence to a length-indexed vector 'Vec a n'.
toVecSeq :: forall {n :: Nat} {a}. Seq n a -> Vec a n
toVecSeq s = case viewLSeq s of
    SeqEmptyL -> VNil
    SeqConsL x rest -> VCons x (toVecSeq rest)

-- | Convert a sequence to an ordinary list in left-to-right order.
toListSeq :: forall {n :: Nat} {a}. Seq n a -> [a]
toListSeq s = case viewLSeq s of
    SeqEmptyL -> []
    SeqConsL x rest -> x : toListSeq rest
