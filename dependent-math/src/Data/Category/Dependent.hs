{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

{- | Setoid-enriched categorical foundations: pointwise function equality,
categories ('Category'), categorical isomorphisms ('IsCatIso', 'HaskCatIso'),
verified endofunctors ('IsFunctor'), and natural transformations ('IsNatTrans').
-}
module Data.Category.Dependent (
    -- * Pointwise function equality (FunExt-free)
    PointwiseEq,
    pwRefl,
    pwSym,
    pwTrans,
    pwCompCong,

    -- * Setoid-enriched categories
    MorEq,
    IdMor,
    CompMor,
    CategoryOps (..),
    Category (..),
    Hask (..),
    HaskEq (..),
    runHask (..),
    idHask (..),
    compHask (..),
    Discrete (..),
    compDiscrete (..),
    PreorderMor (..),
    compPreorder (..),
    ThinEq (..),
    Op (..),
    OpEq (..),
    ProdCat (..),
    UnProd1,
    UnProd2,
    ProdEq (..),

    -- * Categorical isomorphisms
    IsCatIso (..),
    HaskCatIso (..),
    haskCatIsoToIso,
    isoToHaskCatIso,
    haskIsoRefl,
    haskIsoSym,
    haskIsoTrans,

    -- * Verified Hask endofunctors and natural transformations
    FmapOp,
    CompFun,
    IsFunctor (..),
    CertifiedFunctor (..),
    certifiedFmap,
    certifiedToIsFunctor,
    IdentityF (..),
    mapIdentityF (..),
    FlipVec (..),
    mapFlipVec (..),
    identityFunctor,
    maybeFunctor,
    listFunctor,
    vecFunctor,
    pairFunctor,
    eitherFunctor,
    certifiedIdentityFunctor,
    certifiedMaybeFunctor,
    certifiedListFunctor,
    certifiedVecFunctor,
    certifiedPairFunctor,
    certifiedEitherFunctor,
    NtOp,
    IsNatTrans (..),
    IdNT,
    VCompNT,
    MaybeToListNT,
    ListToMaybeNT,
    ReverseShuntNT,
    ToListVecNT,
    toListFlipVec (..),
    idNatTrans,
    vCompNatTrans,
    maybeToListNT,
    listToMaybeNT,
    reverseShuntNT,
    toListVecNT,
) where

import Data.Category.Dependent.Internal (
    Discrete (..),
    FlipVec (..),
    Hask (..),
    IdentityF (..),
    PreorderMor (..),
    compDiscrete (..),
    compHask (..),
    compPreorder (..),
    idHask (..),
    mapFlipVec (..),
    mapIdentityF (..),
    runHask (..),
    toListFlipVec (..),
 )
import Data.Either.Dependent (mapRight (..), mapRightId)
import Data.Function.Dependent (id (..), (.))
import Data.Iso.Dependent (Iso (..), isoRefl, isoSym, isoTrans)
import Data.Kind (Type)
import Data.List.Dependent (map (..), reverseShunt (..), shunt (..))
import Data.List.Dependent.Properties (mapId)
import Data.Maybe.Dependent (fmapMaybe (..), fmapMaybeId, listToMaybe (..), maybeToList (..))
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Tuple.Dependent (secondPair (..))
import Data.Type.Equality.Dependent (Inspect (..), U, cong, cong2, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..), mapVec (..), toListVec (..))
import Prelude (Either (..), Maybe (..))

{- Note [FunExt-free setoid categories and type-level op bridges]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Without a function extensionality axiom, ordinary Haskell functions @a -> b@
are equated pointwise ('PointwiseEq') rather than by propositional equality
@f :~: g@. Following @agda-categories@, 'Category' pairs each hom family with
a morphism equivalence relation 'MorEq'.

Top-level open type families ('MorEq', 'IdMor', 'CompMor', 'FmapOp', 'NtOp')
bridge runtime operations to their certified term-level functions without
hitting constrained-associated-family restrictions or class-method reduction
limits (L5). Endofunctor ('IsFunctor') and natural transformation ('IsNatTrans')
laws are packed as data bundles with erased function quantifiers so callers
avoid runtime overhead for proof-only morphism arguments.
-}

-- | Pointwise propositional equality of two functions (no 'Data.Iso.Dependent.FunExt' axiom).
type PointwiseEq :: forall a {b}. (a %U -> b) -> (a %U -> b) -> Type
type PointwiseEq @a f g = foreach (x :: a) -> f x :~: g x

-- | Reflexivity of pointwise function equality.
pwRefl :: forall {a} {b} (f :: a %U -> b). PointwiseEq f f
pwRefl _ = Refl

-- | Symmetry of pointwise function equality.
pwSym :: forall {a} {b} {f :: a %U -> b} {g :: a %U -> b}. PointwiseEq f g -> PointwiseEq g f
pwSym eq x = sym (eq x)

-- | Transitivity of pointwise function equality.
pwTrans ::
    forall {a} {b} {f :: a %U -> b} {g :: a %U -> b} {h :: a %U -> b}.
    PointwiseEq f g -> PointwiseEq g h -> PointwiseEq f h
pwTrans eq1 eq2 x = trans (eq1 x) (eq2 x)

-- | Composition respects pointwise function equality.
pwCompCong ::
    forall {a} {b} {c}.
    foreach (g1 :: b -> c) ->
    foreach (g2 :: b -> c) ->
    foreach (f1 :: a -> b) ->
    foreach (f2 :: a -> b) ->
    PointwiseEq g1 g2 ->
    PointwiseEq f1 f2 ->
    PointwiseEq (g1 . f1) (g2 . f2)
pwCompCong g1 _ _ f2 eqG eqF x = trans (cong g1 (eqF x)) (eqG (f2 x))

-- | Morphism equivalence relation for a category @hom@.
type family MorEq (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) (f :: hom a b) (g :: hom a b) :: Type

-- | Type-level identity morphism of a category @hom@.
type family IdMor (hom :: obj -> obj -> Type) (a :: obj) :: hom a a

-- | Type-level morphism composition of a category @hom@.
type family
    CompMor
        (hom :: obj -> obj -> Type)
        (a :: obj)
        (b :: obj)
        (c :: obj)
        (g :: hom b c)
        (f :: hom a b) ::
        hom a c

-- | Runtime operations for a category @hom@.
class CategoryOps (hom :: obj -> obj -> Type) where
    -- | Identity morphism at object @a@.
    idCat :: forall (a :: obj). hom a a

    -- | Morphism composition.
    compCat :: forall {a :: obj} {b :: obj} {c :: obj}. hom b c -> hom a b -> hom a c

-- | Setoid-enriched category with verified identity and associativity laws.
class (CategoryOps hom) => Category (hom :: obj -> obj -> Type) where
    -- | Reflexivity of morphism equivalence.
    morRefl :: forall {a :: obj} {b :: obj}. foreach (f :: hom a b) -> MorEq hom a b f f

    -- | Symmetry of morphism equivalence.
    morSym ::
        forall (a :: obj) (b :: obj) (f :: hom a b) (g :: hom a b).
        MorEq hom a b f g -> MorEq hom a b g f

    -- | Transitivity of morphism equivalence.
    morTrans ::
        forall (a :: obj) (b :: obj) (f :: hom a b) (g :: hom a b) (h :: hom a b).
        MorEq hom a b f g -> MorEq hom a b g h -> MorEq hom a b f h

    -- | Left identity law: @CompMor id f == f@.
    idLeft ::
        forall {a :: obj} {b :: obj}.
        foreach (f :: hom a b) -> MorEq hom a b (CompMor hom a b b (IdMor hom b) f) f

    -- | Right identity law: @CompMor f id == f@.
    idRight ::
        forall {a :: obj} {b :: obj}.
        foreach (f :: hom a b) -> MorEq hom a b (CompMor hom a a b f (IdMor hom a)) f

    -- | Associativity law: @(h . g) . f == h . (g . f)@.
    compAssoc ::
        forall {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
        foreach (h :: hom c d) ->
        foreach (g :: hom b c) ->
        foreach (f :: hom a b) ->
        MorEq
            hom
            a
            d
            (CompMor hom a b d (CompMor hom b c d h g) f)
            (CompMor hom a c d h (CompMor hom a b c g f))

-- | Type-level projection of the function inside a 'Hask' morphism.
type family UnHask (f :: Hask a b) :: a %U -> b where
    UnHask (MkHask f) = f

-- | Pointwise equivalence of 'Hask' morphisms.
data HaskEq (f :: Hask a b) (g :: Hask a b) where
    MkHaskEq ::
        forall {a} {b} {f :: Hask a b} {g :: Hask a b}.
        (foreach (x :: a) -> UnHask f x :~: UnHask g x) ->
        HaskEq f g

type instance MorEq Hask a b f g = HaskEq f g
type instance IdMor Hask a = MkHask id
type instance CompMor Hask a b c g f = MkHask (CompFun (UnHask g) (UnHask f))

instance CategoryOps Hask where
    idCat = idHask
    compCat = compHask

instance Category Hask where
    morRefl _ = MkHaskEq (\_ -> Refl)
    morSym (MkHaskEq eq) = MkHaskEq (\x -> sym (eq x))
    morTrans (MkHaskEq eq1) (MkHaskEq eq2) = MkHaskEq (\x -> trans (eq1 x) (eq2 x))
    idLeft h = case h of MkHask _ -> MkHaskEq (\_ -> Refl)
    idRight h = case h of MkHask _ -> MkHaskEq (\_ -> Refl)
    compAssoc h g f = case h of
        MkHask _ -> case g of
            MkHask _ -> case f of
                MkHask _ -> MkHaskEq (\_ -> Refl)

type instance MorEq (Discrete @k) a b f g = f :~: g
type instance IdMor (Discrete @k) a = MkDiscrete Refl
type instance CompMor (Discrete @k) a b c g f = compDiscrete g f

instance CategoryOps (Discrete @k) where
    idCat = MkDiscrete Refl
    compCat = compDiscrete

instance Category (Discrete @k) where
    morRefl _ = Refl
    morSym = sym
    morTrans = trans
    idLeft d = case d of MkDiscrete Refl -> Refl
    idRight d = case d of MkDiscrete Refl -> Refl
    compAssoc h g f = case h of
        MkDiscrete Refl -> case g of
            MkDiscrete Refl -> case f of
                MkDiscrete Refl -> Refl

-- | Proof-irrelevant equivalence for thin preorder categories.
data ThinEq (f :: hom a b) (g :: hom a b) = MkThinEq

type instance MorEq (PreorderMor LE) m n f g = ThinEq f g
type instance IdMor (PreorderMor LE) m = PreId
type instance CompMor (PreorderMor LE) m n p g f = compPreorder g f

instance CategoryOps (PreorderMor LE) where
    idCat = PreId
    compCat = compPreorder

instance Category (PreorderMor LE) where
    morRefl _ = MkThinEq
    morSym MkThinEq = MkThinEq
    morTrans MkThinEq MkThinEq = MkThinEq
    idLeft _ = MkThinEq
    idRight _ = MkThinEq
    compAssoc _ _ _ = MkThinEq

-- | Opposite category reversing morphism direction.
data Op (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) = MkOp (hom b a)

-- | Morphism equivalence lifted to the opposite category.
type OpEq ::
    forall {obj}.
    forall (hom :: obj -> obj -> Type) ->
    forall (a :: obj) ->
    forall (b :: obj) ->
    Op hom a b -> Op hom a b -> Type
data OpEq hom a b f g where
    MkOpEq ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} (f' :: hom b a) (g' :: hom b a).
        MorEq hom b a f' g' ->
        OpEq hom a b (MkOp f') (MkOp g')

type family UnOp (f :: Op hom a b) :: hom b a where
    UnOp (MkOp f) = f

type instance MorEq (Op hom) a b f g = OpEq hom a b f g
type instance IdMor (Op hom) a = MkOp (IdMor hom a)
type instance CompMor (Op hom) a b c g f = MkOp (CompMor hom c b a (UnOp f) (UnOp g))

instance (CategoryOps hom) => CategoryOps (Op hom) where
    idCat = MkOp idCat
    compCat (MkOp g) (MkOp f) = MkOp (compCat f g)

opMorRefl ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj}.
    (Category hom) =>
    foreach (opF :: Op hom a b) ->
    OpEq hom a b opF opF
opMorRefl (MkOp f) = MkOpEq (morRefl @_ @hom f)

opIdLeft ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj}.
    (Category hom) =>
    foreach (opF :: Op hom a b) ->
    OpEq hom a b (CompMor (Op hom) a b b (IdMor (Op hom) b) opF) opF
opIdLeft (MkOp f) = MkOpEq (idRight @_ @hom f)

opIdRight ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj}.
    (Category hom) =>
    foreach (opF :: Op hom a b) ->
    OpEq hom a b (CompMor (Op hom) a a b opF (IdMor (Op hom) a)) opF
opIdRight (MkOp f) = MkOpEq (idLeft @_ @hom f)

opCompAssoc ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
    (Category hom) =>
    foreach (opH :: Op hom c d) ->
    foreach (opG :: Op hom b c) ->
    foreach (opF :: Op hom a b) ->
    OpEq
        hom
        a
        d
        (CompMor (Op hom) a b d (CompMor (Op hom) b c d opH opG) opF)
        (CompMor (Op hom) a c d opH (CompMor (Op hom) a b c opG opF))
opCompAssoc (MkOp h) (MkOp g) (MkOp f) =
    MkOpEq
        ( morSym
            @_
            @hom
            @d
            @a
            @(CompMor hom d c a (CompMor hom c b a f g) h)
            @(CompMor hom d b a f (CompMor hom d c b g h))
            (compAssoc @_ @hom f g h)
        )

instance (Category hom) => Category (Op hom) where
    morRefl = opMorRefl @hom
    morSym (MkOpEq @f' @g' eq) = MkOpEq (morSym @_ @hom @_ @_ @f' @g' eq)
    morTrans (MkOpEq @f' @g' eq1) (MkOpEq @_ @h' eq2) = MkOpEq (morTrans @_ @hom @_ @_ @f' @g' @h' eq1 eq2)
    idLeft = opIdLeft @hom
    idRight = opIdRight @hom
    compAssoc = opCompAssoc @hom

-- | Product category of two hom families.
type ProdCat :: forall {o1} {o2}. (o1 -> o1 -> Type) -> (o2 -> o2 -> Type) -> (o1, o2) -> (o1, o2) -> Type
data ProdCat hom1 hom2 p q where
    -- | Polymorphic identity morphism at any product object @p :: (o1, o2)@.
    ProdId ::
        forall {o1} {o2} {hom1 :: o1 -> o1 -> Type} {hom2 :: o2 -> o2 -> Type} {p :: (o1, o2)}.
        ProdCat hom1 hom2 p p
    -- | Paired morphism from @'(a1, a2)@ to @'(b1, b2)@.
    MkProdMor ::
        forall {o1} {o2} {hom1 :: o1 -> o1 -> Type} {hom2 :: o2 -> o2 -> Type} {a1 :: o1} {b1 :: o1} {a2 :: o2} {b2 :: o2}.
        hom1 a1 b1 ->
        hom2 a2 b2 ->
        ProdCat hom1 hom2 '(a1, a2) '(b1, b2)

-- | Componentwise morphism equivalence in a product category.
type ProdEq ::
    forall {o1} {o2}.
    forall (hom1 :: o1 -> o1 -> Type) ->
    forall (hom2 :: o2 -> o2 -> Type) ->
    forall (p :: (o1, o2)) ->
    forall (q :: (o1, o2)) ->
    ProdCat hom1 hom2 p q -> ProdCat hom1 hom2 p q -> Type
data ProdEq hom1 hom2 p q f g where
    MkProdEq ::
        forall
            {o1}
            {o2}
            {hom1 :: o1 -> o1 -> Type}
            {hom2 :: o2 -> o2 -> Type}
            {a1 :: o1}
            {b1 :: o1}
            {a2 :: o2}
            {b2 :: o2}
            {f :: ProdCat hom1 hom2 '(a1, a2) '(b1, b2)}
            {g :: ProdCat hom1 hom2 '(a1, a2) '(b1, b2)}.
        MorEq hom1 a1 b1 (UnProd1 f) (UnProd1 g) ->
        MorEq hom2 a2 b2 (UnProd2 f) (UnProd2 g) ->
        ProdEq hom1 hom2 '(a1, a2) '(b1, b2) f g

-- | First component of a product-category morphism.
type UnProd1 ::
    forall {o1} {o2} {hom1 :: o1 -> o1 -> Type} {hom2 :: o2 -> o2 -> Type} {a1 :: o1} {a2 :: o2} {b1 :: o1} {b2 :: o2}.
    ProdCat hom1 hom2 '(a1, a2) '(b1, b2) ->
    hom1 a1 b1
type family UnProd1 f where
    UnProd1 (ProdId :: ProdCat hom1 _ '(a1, _) '(a1, _)) = IdMor hom1 a1
    UnProd1 (MkProdMor f1 _) = f1

-- | Second component of a product-category morphism.
type UnProd2 ::
    forall {o1} {o2} {hom1 :: o1 -> o1 -> Type} {hom2 :: o2 -> o2 -> Type} {a1 :: o1} {a2 :: o2} {b1 :: o1} {b2 :: o2}.
    ProdCat hom1 hom2 '(a1, a2) '(b1, b2) ->
    hom2 a2 b2
type family UnProd2 f where
    UnProd2 (ProdId :: ProdCat _ hom2 '(_, a2) '(_, a2)) = IdMor hom2 a2
    UnProd2 (MkProdMor _ f2) = f2

type instance MorEq (ProdCat hom1 hom2) p q f g = ProdEq hom1 hom2 p q f g
type instance IdMor (ProdCat hom1 hom2) p = ProdId
type instance
    CompMor (ProdCat hom1 hom2) '(a1, a2) '(b1, b2) '(c1, c2) g f =
        MkProdMor
            (CompMor hom1 a1 b1 c1 (UnProd1 g) (UnProd1 f))
            (CompMor hom2 a2 b2 c2 (UnProd2 g) (UnProd2 f))

instance (CategoryOps hom1, CategoryOps hom2) => CategoryOps (ProdCat hom1 hom2) where
    idCat = ProdId
    compCat ProdId f = f
    compCat g ProdId = g
    compCat (MkProdMor g1 g2) (MkProdMor f1 f2) = MkProdMor (compCat g1 f1) (compCat g2 f2)

-- | Witness that morphisms @to@ and @from@ are mutual inverses in a 'Category'.
type IsCatIso ::
    forall {obj}.
    forall (hom :: obj -> obj -> Type) ->
    forall (a :: obj) ->
    forall (b :: obj) ->
    hom a b -> hom b a -> Type
data IsCatIso hom a b to from where
    MkIsCatIso ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {to :: hom a b} {from :: hom b a}.
        MorEq hom a a (CompMor hom a b a from to) (IdMor hom a) ->
        MorEq hom b b (CompMor hom b a b to from) (IdMor hom b) ->
        IsCatIso hom a b to from

-- | Packed categorical isomorphism in 'Hask' backed by 'Iso'.
newtype HaskCatIso a b = MkHaskCatIso {unHaskCatIso :: Iso a b}

-- | Convert a categorical isomorphism in 'Hask' into an 'Iso'.
haskCatIsoToIso :: forall a b. HaskCatIso a b -> Iso a b
haskCatIsoToIso (MkHaskCatIso iso) = iso

-- | Convert an 'Iso' into a categorical isomorphism in 'Hask'.
isoToHaskCatIso :: forall a b. Iso a b -> HaskCatIso a b
isoToHaskCatIso = MkHaskCatIso

-- | Reflexivity of categorical isomorphism in 'Hask'.
haskIsoRefl :: forall a. HaskCatIso a a
haskIsoRefl = MkHaskCatIso isoRefl

-- | Symmetry of categorical isomorphism in 'Hask'.
haskIsoSym :: forall a b. HaskCatIso a b -> HaskCatIso b a
haskIsoSym (MkHaskCatIso iso) = MkHaskCatIso (isoSym iso)

-- | Transitivity of categorical isomorphism in 'Hask'.
haskIsoTrans :: forall a b c. HaskCatIso a b -> HaskCatIso b c -> HaskCatIso a c
haskIsoTrans (MkHaskCatIso i1) (MkHaskCatIso i2) = MkHaskCatIso (isoTrans i1 i2)

-- | Type-level function composition helper for functor laws.
type CompFun :: forall {a} {b} {c}. (b %U -> c) -> (a %U -> b) -> a %U -> c
type CompFun g h = \y -> g (h y)

-- | Type-level functor mapping bridge for an endofunctor @f@.
type family FmapOp (f :: Type -> Type) a b (h :: a %U -> b) (x :: f a) :: f b

{- | Endofunctor bundle on 'Hask' pairing a runtime mapper with laws stated over
'FmapOp'. Note that 'MkIsFunctor' does not tie its runtime mapper argument to
'FmapOp'; use 'CertifiedFunctor' when the runtime mapper itself must be
witnessed equal to 'FmapOp' via 'Inspect'.
-}
data IsFunctor (f :: Type -> Type) where
    MkIsFunctor ::
        (forall a b. (a -> b) -> f a -> f b) ->
        (forall a. foreach (x :: f a) -> FmapOp f a a id x :~: x) ->
        ( forall a b c (g :: b %U -> c) (h :: a %U -> b).
          foreach (x :: f a) ->
          FmapOp f a c (CompFun g h) x :~: FmapOp f b c g (FmapOp f a b h x)
        ) ->
        IsFunctor f

{- | Certified endofunctor bundle on 'Hask' whose runtime mapper returns an
'Inspect' witness tying every output directly to 'FmapOp', ensuring that the
runtime function and the identity/composition laws govern the same operation.
-}
data CertifiedFunctor (f :: Type -> Type) where
    MkCertifiedFunctor ::
        ( forall a b.
          foreach (h :: Hask a b) ->
          foreach (x :: f a) ->
          Inspect (FmapOp f a b (UnHask h) x)
        ) ->
        (forall a. foreach (x :: f a) -> FmapOp f a a id x :~: x) ->
        ( forall a b c (g :: b %U -> c) (h :: a %U -> b).
          foreach (x :: f a) ->
          FmapOp f a c (CompFun g h) x :~: FmapOp f b c g (FmapOp f a b h x)
        ) ->
        CertifiedFunctor f

-- | Run the certified functor mapper, discarding its 'Inspect' proof witness.
certifiedFmap :: forall f a b. CertifiedFunctor f -> (a -> b) -> f a -> f b
certifiedFmap (MkCertifiedFunctor eval _ _) h x =
    let mh = MkHask h
     in case eval mh x of
            Reveal y Refl -> y

-- | Downgrade a 'CertifiedFunctor' into an 'IsFunctor' bundle.
certifiedToIsFunctor :: forall f. CertifiedFunctor f -> IsFunctor f
certifiedToIsFunctor cf@(MkCertifiedFunctor _ lawId lawComp) =
    MkIsFunctor
        (certifiedFmap cf)
        (\ @a -> lawId @a)
        (\ @a @b @c @g @h -> lawComp @a @b @c @g @h)

type instance FmapOp IdentityF a b h x = mapIdentityF h x

identityFId :: forall a. foreach (x :: IdentityF a) -> mapIdentityF id x :~: x
identityFId (MkIdentityF _) = Refl

identityFComp ::
    forall a b c (g :: b %U -> c) (h :: a %U -> b).
    foreach (x :: IdentityF a) ->
    mapIdentityF (CompFun g h) x :~: mapIdentityF g (mapIdentityF h x)
identityFComp (MkIdentityF _) = Refl

-- | Verified functor bundle for 'IdentityF'.
identityFunctor :: IsFunctor IdentityF
identityFunctor =
    MkIsFunctor
        mapIdentityF
        identityFId
        (\ @a @b @c @g @h -> identityFComp @a @b @c @g @h)

type instance FmapOp Maybe a b h x = fmapMaybe h x

fmapMaybeCompFun ::
    forall a b c (g :: b %U -> c) (h :: a %U -> b).
    foreach (mx :: Maybe a) ->
    fmapMaybe (CompFun g h) mx :~: fmapMaybe g (fmapMaybe h mx)
fmapMaybeCompFun Nothing = Refl
fmapMaybeCompFun (Just _) = Refl

-- | Verified functor bundle for 'Maybe'.
maybeFunctor :: IsFunctor Maybe
maybeFunctor =
    MkIsFunctor
        fmapMaybe
        fmapMaybeId
        (\ @a @b @c @g @h -> fmapMaybeCompFun @a @b @c @g @h)

type instance FmapOp [] a b h x = map h x

mapCompFun ::
    forall a b c (g :: b %U -> c) (h :: a %U -> b).
    foreach (xs :: [a]) ->
    map (CompFun g h) xs :~: map g (map h xs)
mapCompFun [] = Refl
mapCompFun (_ : xs) = cong2 (:) Refl (mapCompFun @a @b @c @g @h xs)

-- | Verified functor bundle for ordinary lists '[]'.
listFunctor :: IsFunctor []
listFunctor =
    MkIsFunctor
        map
        mapId
        (\ @a @b @c @g @h -> mapCompFun @a @b @c @g @h)

mapVecId :: forall a (n :: Nat). foreach (xs :: Vec a n) -> mapVec id xs :~: xs
mapVecId VNil = Refl
mapVecId (VCons x xs) = cong (VCons x) (mapVecId xs)

mapVecCompFun ::
    forall a b c (n :: Nat) (g :: b %U -> c) (h :: a %U -> b).
    foreach (xs :: Vec a n) ->
    mapVec (CompFun g h) xs :~: mapVec g (mapVec h xs)
mapVecCompFun VNil = Refl
mapVecCompFun (VCons _ xs) = cong2 VCons Refl (mapVecCompFun @a @b @c @_ @g @h xs)

type instance FmapOp (FlipVec n) a b h x = mapFlipVec h x

-- | Verified functor bundle for @FlipVec n@.
vecFunctor :: forall (n :: Nat). IsFunctor (FlipVec n)
vecFunctor =
    MkIsFunctor
        mapFlipVec
        (\v -> case v of MkFlipVec xs -> cong MkFlipVec (mapVecId xs))
        (\ @a @b @c @g @h v -> case v of MkFlipVec xs -> cong MkFlipVec (mapVecCompFun @a @b @c @n @g @h xs))

type instance FmapOp ((,) e) a b h x = secondPair h x

secondPairId :: forall e a. foreach (p :: (e, a)) -> secondPair id p :~: p
secondPairId (_, _) = Refl

secondPairCompFun ::
    forall e a b c (g :: b %U -> c) (h :: a %U -> b).
    foreach (p :: (e, a)) ->
    secondPair (CompFun g h) p :~: secondPair g (secondPair h p)
secondPairCompFun (_, _) = Refl

-- | Verified functor bundle for @((,) e)@.
pairFunctor :: forall e. IsFunctor ((,) e)
pairFunctor =
    MkIsFunctor
        secondPair
        secondPairId
        (\ @a @b @c @g @h -> secondPairCompFun @e @a @b @c @g @h)

type instance FmapOp (Either e) a b h x = mapRight h x

mapRightCompFun ::
    forall e a b c (g :: b %U -> c) (h :: a %U -> b).
    foreach (x :: Either e a) ->
    mapRight (CompFun g h) x :~: mapRight g (mapRight h x)
mapRightCompFun (Left _) = Refl
mapRightCompFun (Right _) = Refl

-- | Verified functor bundle for @(Either e)@.
eitherFunctor :: forall e. IsFunctor (Either e)
eitherFunctor =
    MkIsFunctor
        mapRight
        mapRightId
        (\ @a @b @c @g @h -> mapRightCompFun @e @a @b @c @g @h)

-- | Certified functor bundle for 'IdentityF' tying runtime mapping to 'FmapOp'.
certifiedIdentityFunctor :: CertifiedFunctor IdentityF
certifiedIdentityFunctor =
    MkCertifiedFunctor
        (\(MkHask h) x -> Reveal (mapIdentityF h x) Refl)
        identityFId
        (\ @a @b @c @g @h -> identityFComp @a @b @c @g @h)

-- | Certified functor bundle for 'Maybe' tying runtime mapping to 'FmapOp'.
certifiedMaybeFunctor :: CertifiedFunctor Maybe
certifiedMaybeFunctor =
    MkCertifiedFunctor
        (\(MkHask h) x -> Reveal (fmapMaybe h x) Refl)
        fmapMaybeId
        (\ @a @b @c @g @h -> fmapMaybeCompFun @a @b @c @g @h)

-- | Certified functor bundle for lists '[]' tying runtime mapping to 'FmapOp'.
certifiedListFunctor :: CertifiedFunctor []
certifiedListFunctor =
    MkCertifiedFunctor
        (\(MkHask h) x -> Reveal (map h x) Refl)
        mapId
        (\ @a @b @c @g @h -> mapCompFun @a @b @c @g @h)

-- | Certified functor bundle for @FlipVec n@ tying runtime mapping to 'FmapOp'.
certifiedVecFunctor :: forall (n :: Nat). CertifiedFunctor (FlipVec n)
certifiedVecFunctor =
    MkCertifiedFunctor
        (\(MkHask h) x -> Reveal (mapFlipVec h x) Refl)
        (\v -> case v of MkFlipVec xs -> cong MkFlipVec (mapVecId xs))
        (\ @a @b @c @g @h v -> case v of MkFlipVec xs -> cong MkFlipVec (mapVecCompFun @a @b @c @n @g @h xs))

-- | Certified functor bundle for @((,) e)@ tying runtime mapping to 'FmapOp'.
certifiedPairFunctor :: forall e. CertifiedFunctor ((,) e)
certifiedPairFunctor =
    MkCertifiedFunctor
        (\(MkHask h) x -> Reveal (secondPair h x) Refl)
        secondPairId
        (\ @a @b @c @g @h -> secondPairCompFun @e @a @b @c @g @h)

-- | Certified functor bundle for @(Either e)@ tying runtime mapping to 'FmapOp'.
certifiedEitherFunctor :: forall e. CertifiedFunctor (Either e)
certifiedEitherFunctor =
    MkCertifiedFunctor
        (\(MkHask h) x -> Reveal (mapRight h x) Refl)
        mapRightId
        (\ @a @b @c @g @h -> mapRightCompFun @e @a @b @c @g @h)

-- | Type-level bridge for a tag-indexed natural transformation @tag :: f ~> g@.
type family NtOp (tag :: Type) (f :: Type -> Type) (g :: Type -> Type) a (x :: f a) :: g a

-- | Verified natural transformation bundle between endofunctors @f@ and @g@.
data IsNatTrans (tag :: Type) (f :: Type -> Type) (g :: Type -> Type) where
    MkIsNatTrans ::
        (forall a. f a -> g a) ->
        ( forall a b (h :: a %U -> b).
          foreach (x :: f a) ->
          FmapOp g a b h (NtOp tag f g a x) :~: NtOp tag f g b (FmapOp f a b h x)
        ) ->
        IsNatTrans tag f g

-- | Identity natural transformation tag.
data IdNT

type instance NtOp IdNT f f a x = x

-- | Identity natural transformation for any endofunctor @f@.
idNatTrans :: forall f. IsNatTrans IdNT f f
idNatTrans = MkIsNatTrans id (\ @_ @_ @_ _ -> Refl)

-- | Vertical composition tag for natural transformations @t2 :: g ~> k@ and @t1 :: f ~> g@.
data VCompNT (t2 :: Type) (t1 :: Type) (g :: Type -> Type)

type instance NtOp (VCompNT t2 t1 g) f k a x = NtOp t2 g k a (NtOp t1 f g a x)

-- | Vertical composition of two natural transformations.
vCompNatTrans ::
    forall t2 t1 f g k.
    IsNatTrans t2 g k ->
    IsNatTrans t1 f g ->
    ( forall a b (h :: a %U -> b).
      foreach (x :: f a) ->
      FmapOp k a b h (NtOp t2 g k a (NtOp t1 f g a x))
        :~: NtOp t2 g k b (NtOp t1 f g b (FmapOp f a b h x))
    ) ->
    IsNatTrans (VCompNT t2 t1 g) f k
vCompNatTrans (MkIsNatTrans nt2 _) (MkIsNatTrans nt1 _) nat =
    MkIsNatTrans (nt2 . nt1) (\ @a @b @h -> nat @a @b @h)

-- | Tag for the natural transformation 'maybeToList'.
data MaybeToListNT

type instance NtOp MaybeToListNT Maybe [] a x = maybeToList x

maybeToListNat ::
    forall a b (h :: a %U -> b).
    foreach (mx :: Maybe a) ->
    map h (maybeToList mx) :~: maybeToList (fmapMaybe h mx)
maybeToListNat Nothing = Refl
maybeToListNat (Just _) = Refl

-- | Verified natural transformation 'maybeToList' from 'Maybe' to '[]'.
maybeToListNT :: IsNatTrans MaybeToListNT Maybe []
maybeToListNT = MkIsNatTrans maybeToList (\ @a @b @h -> maybeToListNat @a @b @h)

-- | Tag for the natural transformation 'listToMaybe'.
data ListToMaybeNT

type instance NtOp ListToMaybeNT [] Maybe a x = listToMaybe x

listToMaybeNat ::
    forall a b (h :: a %U -> b).
    foreach (xs :: [a]) ->
    fmapMaybe h (listToMaybe xs) :~: listToMaybe (map h xs)
listToMaybeNat [] = Refl
listToMaybeNat (_ : _) = Refl

-- | Verified natural transformation 'listToMaybe' from '[]' to 'Maybe'.
listToMaybeNT :: IsNatTrans ListToMaybeNT [] Maybe
listToMaybeNT = MkIsNatTrans listToMaybe (\ @a @b @h -> listToMaybeNat @a @b @h)

-- | Tag for the natural transformation 'reverseShunt'.
data ReverseShuntNT

type instance NtOp ReverseShuntNT [] [] a x = reverseShunt x

mapShunt ::
    forall a b (h :: a %U -> b).
    foreach (xs :: [a]) ->
    foreach (acc :: [a]) ->
    map h (shunt xs acc) :~: shunt (map h xs) (map h acc)
mapShunt [] _ = Refl
mapShunt (x : xs) acc = mapShunt @a @b @h xs (x : acc)

reverseShuntNat ::
    forall a b (h :: a %U -> b).
    foreach (xs :: [a]) ->
    map h (reverseShunt xs) :~: reverseShunt (map h xs)
reverseShuntNat xs = mapShunt @a @b @h xs []

-- | Verified natural transformation 'reverseShunt' from '[]' to '[]'.
reverseShuntNT :: IsNatTrans ReverseShuntNT [] []
reverseShuntNT = MkIsNatTrans reverseShunt (\ @a @b @h -> reverseShuntNat @a @b @h)

-- | Tag for the natural transformation 'toListVec'.
data ToListVecNT

type instance NtOp ToListVecNT (FlipVec n) [] a x = toListFlipVec x

toListVecNat ::
    forall (n :: Nat) a b (h :: a %U -> b).
    foreach (xs :: Vec a n) ->
    map h (toListVec xs) :~: toListVec (mapVec h xs)
toListVecNat VNil = Refl
toListVecNat (VCons _ xs) = cong2 (:) Refl (toListVecNat @_ @a @b @h xs)

-- | Verified natural transformation 'toListVec' from @FlipVec n@ to '[]'.
toListVecNT :: forall (n :: Nat). IsNatTrans ToListVecNT (FlipVec n) []
toListVecNT =
    MkIsNatTrans
        toListFlipVec
        (\ @a @b @h v -> case v of MkFlipVec xs -> toListVecNat @n @a @b @h xs)
