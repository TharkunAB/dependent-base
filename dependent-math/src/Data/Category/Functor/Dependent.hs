{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | General setoid-enriched categories ('GenCat'), general functors
('GenFunctor'), full/faithful/essentially surjective predicates, general
natural transformations ('GenNatTrans'), vertical and horizontal composition,
the interchange law, natural isomorphisms, equivalence of categories, and
functor categories ('FunCat').
-}
module Data.Category.Functor.Dependent (
    -- * Constraint dictionary and setoid-enriched categories
    Dict (..),
    CatObj,
    EqMor (..),
    GenCat (..),
    PropagatesObj (..),
    (~==),
    compCongL,
    compCongR,
    compStepL,

    -- * Concrete setoid-enriched categories
    HaskCat (..),
    EvalHask,
    evalHaskSpec,
    evalHask,
    HaskCatEq (..),
    haskToHaskCat,
    haskCatToHask,
    OpCat (..),
    UnOpCat,
    unOpCatSpec,
    OpCatEq (..),
    ProdCatObj,
    ProdCatEq (..),

    -- * Categorical isomorphisms
    GenCatIso (..),
    IsGenCatIso (..),
    genCatIsoRefl,
    genCatIsoSym,
    genCatIsoTrans,
    genCatIsoUniqueInv,

    -- * General functors
    FObj,
    FMap,
    FunctorExtra,
    GenFunctor (..),
    IdF,
    CompF,
    OpF,
    functorPreservesIso,

    -- * Full, faithful, and essentially surjective functors
    FullPreimage (..),
    IsFull (..),
    IsFaithful (..),
    IsEssSurj (..),
    FullAndFaithful (..),
    fullFaithfulReflectsIso,

    -- * General natural transformations and whiskering
    NtComp,
    GenNatTrans (..),
    IdGenNT,
    idGenNT,
    VCompGenNT,
    vCompGenNT,
    WhiskerLNT,
    whiskerL,
    WhiskerRNT,
    whiskerR,
    HCompGenNT,
    hCompGenNT,
    interchangeLaw,

    -- * Natural isomorphisms and equivalence of categories
    GenNatIso (..),
    natIsoRefl,
    natIsoSym,
    natIsoTrans,
    CatEquiv (..),

    -- * Functor category @[C, D]@
    FunCat (..),
    FunHComp,
    funHComp,
    EvalFunComp,
    funDomObj,
    funCodObj,
    evalFunSpec,
    FunCatEq (..),

    -- * Concrete verified general functors
    KnownPeano (..),
    HaskMaybeF,
    HaskListF,
    HaskPairF,
    HaskEitherF,
    NatSuccF,
    NatPlusF,
    maybeHaskMap,
    listHaskMap,
    pairHaskMap,
    eitherHaskMap,
) where

import Data.Category.Dependent (
    CompMor,
    Discrete (..),
    Hask (..),
    IdMor,
    MorEq,
    PreorderMor (..),
    ProdCat (..),
    ThinEq (..),
    UnProd1,
    UnProd2,
    compDiscrete,
    compPreorder,
 )
import Data.Decision (Void, absurd)
import Data.Either.Dependent (mapRight (..))
import Data.Kind (Constraint, Type)
import Data.List.Dependent (map (..), (++) (..))
import Data.Maybe.Dependent (fmapMaybe (..))
import Data.Nat.Dependent (LE (..), Nat (..), plus (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Tuple.Dependent (secondPair (..))
import Data.Type.Equality.Dependent (Inspect (..), cong, cong2, sym, trans, (:~:) (Refl))
import Prelude (Either (..), Maybe (..))

{- Note [General setoid-enriched categories and FunCat]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following @agda-categories@, every category @hom :: obj -> obj -> Type@ pairs
its morphisms with a setoid equivalence @MorEq hom a b f g@ (wrapped in the
injective newtype 'EqMor' so equational chains '(~==)' infer all indices
automatically) and an object well-formedness constraint 'CatObj'.

To avoid higher-rank constructor promotion issues, morphism types such as
'HaskCat' and 'FunCat' include explicit identity and composition constructors
('HaskId'/'HaskComp', 'FunId'/'FunComp') alongside a base constructor for
primitive functions or tagged natural transformations. Closed type families
('EvalHask', 'EvalFunComp') evaluate morphisms definitionally, while runtime
evaluators ('evalHaskSpec', 'evalFunSpec') pair each runtime result with its
'Inspect' witness.
-}

-- | First-class constraint dictionary for passing object invariants across functors.
data Dict (c :: Constraint) where
    Dict :: (c) => Dict c

-- | Object well-formedness constraint for a general setoid-enriched category.
type family CatObj (hom :: obj -> obj -> Type) (a :: obj) :: Constraint

-- | Injective newtype wrapper around 'MorEq' for automatic type inference in chains.
newtype EqMor (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) (f :: hom a b) (g :: hom a b) = MkEqMor
    { unEqMor :: MorEq hom a b f g
    }

-- | Setoid-enriched category with runtime spec evaluators and congruence laws.
class GenCat (hom :: obj -> obj -> Type) where
    -- | Identity morphism paired with its type-level 'IdMor' witness.
    idSpec :: forall (a :: obj). (CatObj hom a) => Inspect (IdMor hom a)

    -- | Composition paired with its type-level 'CompMor' witness.
    compSpec ::
        forall {a :: obj} {b :: obj} {c :: obj}.
        (CatObj hom a, CatObj hom b, CatObj hom c) =>
        foreach (g :: hom b c) ->
        foreach (f :: hom a b) ->
        Inspect (CompMor hom a b c g f)

    -- | Reflexivity of morphism equivalence.
    eqRefl ::
        forall {a :: obj} {b :: obj} {f :: hom a b}.
        (CatObj hom a, CatObj hom b) =>
        EqMor hom a b f f

    -- | Symmetry of morphism equivalence.
    eqSym ::
        forall {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b}.
        (CatObj hom a, CatObj hom b) =>
        EqMor hom a b f g ->
        EqMor hom a b g f

    -- | Transitivity of morphism equivalence.
    eqTrans ::
        forall {a :: obj} {b :: obj} {f :: hom a b} {g :: hom a b} {h :: hom a b}.
        (CatObj hom a, CatObj hom b) =>
        EqMor hom a b f g ->
        EqMor hom a b g h ->
        EqMor hom a b f h

    -- | Composition respects morphism equivalence in both arguments.
    compCong ::
        forall {a :: obj} {b :: obj} {c :: obj}.
        (CatObj hom a, CatObj hom b, CatObj hom c) =>
        foreach (g1 :: hom b c) ->
        foreach (g2 :: hom b c) ->
        foreach (f1 :: hom a b) ->
        foreach (f2 :: hom a b) ->
        EqMor hom b c g1 g2 ->
        EqMor hom a b f1 f2 ->
        EqMor hom a c (CompMor hom a b c g1 f1) (CompMor hom a b c g2 f2)

    -- | Left identity law: @id . f == f@.
    idLeftE ::
        forall {a :: obj} {b :: obj}.
        (CatObj hom a, CatObj hom b) =>
        foreach (f :: hom a b) ->
        EqMor hom a b (CompMor hom a b b (IdMor hom b) f) f

    -- | Right identity law: @f . id == f@.
    idRightE ::
        forall {a :: obj} {b :: obj}.
        (CatObj hom a, CatObj hom b) =>
        foreach (f :: hom a b) ->
        EqMor hom a b (CompMor hom a a b f (IdMor hom a)) f

    -- | Associativity law: @(h . g) . f == h . (g . f)@.
    compAssocE ::
        forall {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
        (CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d) =>
        foreach (h :: hom c d) ->
        foreach (g :: hom b c) ->
        foreach (f :: hom a b) ->
        EqMor
            hom
            a
            d
            (CompMor hom a b d (CompMor hom b c d h g) f)
            (CompMor hom a c d h (CompMor hom a b c g f))

infixr 2 ~==

-- | Infix transitivity chain for injective 'EqMor' proofs.
(~==) ::
    forall
        {obj}
        {hom :: obj -> obj -> Type}
        {a :: obj}
        {b :: obj}
        {f :: hom a b}
        {g :: hom a b}
        {h :: hom a b}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    EqMor hom a b f g ->
    EqMor hom a b g h ->
    EqMor hom a b f h
(~==) = eqTrans

-- | Left congruence of composition: if @g1 == g2@ then @g1 . f == g2 . f@.
compCongL ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g1 :: hom b c) ->
    foreach (g2 :: hom b c) ->
    foreach (f :: hom a b) ->
    EqMor hom b c g1 g2 ->
    EqMor hom a c (CompMor hom a b c g1 f) (CompMor hom a b c g2 f)
compCongL g1 g2 f eqG = compCong g1 g2 f f eqG eqRefl

-- | Right congruence of composition: if @f1 == f2@ then @g . f1 == g . f2@.
compCongR ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g :: hom b c) ->
    foreach (f1 :: hom a b) ->
    foreach (f2 :: hom a b) ->
    EqMor hom a b f1 f2 ->
    EqMor hom a c (CompMor hom a b c g f1) (CompMor hom a b c g f2)
compCongR g f1 f2 eqF = compCong g g f1 f2 eqRefl eqF

{- | Left-associated composition step: from @h . g == m@ and @m . f == k@,
derive @h . (g . f) == k@.
-}
compStepL ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {c :: obj} {d :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c, CatObj hom d) =>
    foreach (h :: hom c d) ->
    foreach (g :: hom b c) ->
    foreach (f :: hom a b) ->
    foreach (m :: hom b d) ->
    foreach (k :: hom a d) ->
    EqMor hom b d (CompMor hom b c d h g) m ->
    EqMor hom a d (CompMor hom a b d m f) k ->
    EqMor hom a d (CompMor hom a c d h (CompMor hom a b c g f)) k
compStepL h g f m _ eqHG eqMF =
    case compSpec @_ @hom h g of
        Reveal hg Refl -> eqSym (compAssocE h g f) ~== compCongL hg m f eqHG ~== eqMF

-- ---------------------------------------------------------------------------
-- Concrete categories: HaskCat, Discrete, PreorderMor LE, OpCat, ProdCat
-- ---------------------------------------------------------------------------

-- | Morphisms in the category of Haskell types with explicit identity, composition, and standard operations.
data HaskCat a b where
    HaskId :: HaskCat a a
    HaskComp :: HaskCat b c -> HaskCat a b -> HaskCat a c
    HaskFn :: (a -> b) -> HaskCat a b
    HaskMapMaybe :: HaskCat a b -> HaskCat (Maybe a) (Maybe b)
    HaskMapList :: HaskCat a b -> HaskCat [a] [b]
    HaskMapPair :: HaskCat a b -> HaskCat (e, a) (e, b)
    HaskMapEither :: HaskCat a b -> HaskCat (Either e a) (Either e b)
    HaskJust :: HaskCat a (Maybe a)
    HaskJoinMaybe :: HaskCat (Maybe (Maybe a)) (Maybe a)
    HaskSingleton :: HaskCat a [a]
    HaskConcat :: HaskCat [[a]] [a]
    HaskFst :: HaskCat (a, b) a
    HaskSnd :: HaskCat (a, b) b
    HaskPairFan :: HaskCat c a -> HaskCat c b -> HaskCat c (a, b)
    HaskLeft :: HaskCat a (Either a b)
    HaskRight :: HaskCat b (Either a b)
    HaskEitherFan :: HaskCat a c -> HaskCat b c -> HaskCat (Either a b) c
    HaskToUnit :: HaskCat a ()
    HaskAbsurd :: HaskCat Void a
    HaskDupPair :: HaskCat (e, a) (e, (e, a))

-- | Concatenate a list of lists (certified structural recursion for 'HaskConcat').
concatList :: forall a. [[a]] -> [a]
concatList [] = []
concatList (xs : xss) = xs ++ concatList xss

-- | Flatten nested 'Maybe' values (for 'HaskJoinMaybe').
joinMaybeVal :: forall a. Maybe (Maybe a) -> Maybe a
joinMaybeVal Nothing = Nothing
joinMaybeVal (Just mx) = mx

-- | Type-level evaluation of a 'HaskCat' morphism on an argument.
type EvalHask :: forall {a} {b}. HaskCat a b -> a -> b
type family EvalHask f x where
    EvalHask HaskId x = x
    EvalHask (HaskComp g f) x = EvalHask g (EvalHask f x)
    EvalHask (HaskFn fn) x = fn x
    EvalHask (HaskMapMaybe _) Nothing = Nothing
    EvalHask (HaskMapMaybe m) (Just x) = Just (EvalHask m x)
    EvalHask (HaskMapList _) '[] = '[]
    EvalHask (HaskMapList m) (x : xs) = EvalHask m x : EvalHask (HaskMapList m) xs
    EvalHask (HaskMapPair m) '(e, x) = '(e, EvalHask m x)
    EvalHask (HaskMapEither _) (Left e) = Left e
    EvalHask (HaskMapEither m) (Right x) = Right (EvalHask m x)
    EvalHask HaskJust x = Just x
    EvalHask HaskJoinMaybe mmx = joinMaybeVal mmx
    EvalHask HaskSingleton x = '[x]
    EvalHask HaskConcat xss = concatList xss
    EvalHask HaskFst '(x, _) = x
    EvalHask HaskSnd '(_, y) = y
    EvalHask (HaskPairFan f g) c = '(EvalHask f c, EvalHask g c)
    EvalHask HaskLeft x = Left x
    EvalHask HaskRight y = Right y
    EvalHask (HaskEitherFan f _) (Left x) = EvalHask f x
    EvalHask (HaskEitherFan _ g) (Right y) = EvalHask g y
    EvalHask HaskToUnit _ = '()
    EvalHask HaskAbsurd v = absurd v
    EvalHask HaskDupPair '(e, x) = '(e, '(e, x))

revealNothing :: forall b. Inspect (Nothing :: Maybe b)
revealNothing = Reveal Nothing Refl

revealNil :: forall b. Inspect ('[] :: [b])
revealNil = Reveal [] Refl

-- | Runtime evaluation of a 'HaskCat' morphism paired with its 'EvalHask' proof.
evalHaskSpec ::
    forall {a} {b}.
    foreach (f :: HaskCat a b) ->
    foreach (x :: a) ->
    Inspect (EvalHask f x)
evalHaskSpec HaskId = \x -> Reveal x Refl
evalHaskSpec (HaskComp g f) = \x -> case evalHaskSpec f x of
    Reveal y Refl -> evalHaskSpec g y
evalHaskSpec (HaskFn fn) = \x -> Reveal (fn x) Refl
evalHaskSpec (HaskMapMaybe m) = goMaybe m
  where
    goMaybe ::
        forall {a1} {b1}.
        foreach (m1 :: HaskCat a1 b1) ->
        foreach (mx :: Maybe a1) ->
        Inspect (EvalHask (HaskMapMaybe m1) mx)
    goMaybe _ Nothing = revealNothing
    goMaybe m1 (Just x) = case evalHaskSpec m1 x of
        Reveal y Refl -> Reveal (Just y) Refl
evalHaskSpec (HaskMapList m) = goList m
  where
    goList ::
        forall {a1} {b1}.
        foreach (m1 :: HaskCat a1 b1) ->
        foreach (xs :: [a1]) ->
        Inspect (EvalHask (HaskMapList m1) xs)
    goList _ [] = revealNil
    goList m1 (x : xs) = case evalHaskSpec m1 x of
        Reveal y Refl -> case goList m1 xs of
            Reveal ys Refl -> Reveal (y : ys) Refl
evalHaskSpec (HaskMapPair m) = goPair m
  where
    goPair ::
        forall {e1} {a1} {b1}.
        foreach (m1 :: HaskCat a1 b1) ->
        foreach (p :: (e1, a1)) ->
        Inspect (EvalHask (HaskMapPair m1) p)
    goPair m1 (e, x) = case evalHaskSpec m1 x of
        Reveal y Refl -> Reveal (e, y) Refl
evalHaskSpec (HaskMapEither m) = goEither m
  where
    goEither ::
        forall {e1} {a1} {b1}.
        foreach (m1 :: HaskCat a1 b1) ->
        foreach (ex :: Either e1 a1) ->
        Inspect (EvalHask (HaskMapEither m1) ex)
    goEither _ (Left e) = Reveal (Left e) Refl
    goEither m1 (Right x) = case evalHaskSpec m1 x of
        Reveal y Refl -> Reveal (Right y) Refl
evalHaskSpec HaskJust = goJust
  where
    goJust :: forall {a1}. foreach (x :: a1) -> Inspect (EvalHask HaskJust x)
    goJust x = Reveal (Just x) Refl
evalHaskSpec HaskJoinMaybe = goJoin
  where
    goJoin :: forall {a1}. foreach (mmx :: Maybe (Maybe a1)) -> Inspect (EvalHask HaskJoinMaybe mmx)
    goJoin Nothing = revealNothing
    goJoin (Just mx) = Reveal mx Refl
evalHaskSpec HaskSingleton = goSing
  where
    goSing :: forall {a1}. foreach (x :: a1) -> Inspect (EvalHask HaskSingleton x)
    goSing x = Reveal [x] Refl
evalHaskSpec HaskConcat = goConcat
  where
    goConcat :: forall {a1}. foreach (xss :: [[a1]]) -> Inspect (EvalHask HaskConcat xss)
    goConcat xss = Reveal (concatList xss) Refl
evalHaskSpec HaskFst = goFst
  where
    goFst :: forall {a1} {b1}. foreach (p :: (a1, b1)) -> Inspect (EvalHask HaskFst p)
    goFst (x, _) = Reveal x Refl
evalHaskSpec HaskSnd = goSnd
  where
    goSnd :: forall {a1} {b1}. foreach (p :: (a1, b1)) -> Inspect (EvalHask HaskSnd p)
    goSnd (_, y) = Reveal y Refl
evalHaskSpec (HaskPairFan f g) = goFan f g
  where
    goFan ::
        forall {c1} {a1} {b1}.
        foreach (f1 :: HaskCat c1 a1) ->
        foreach (g1 :: HaskCat c1 b1) ->
        foreach (c :: c1) ->
        Inspect (EvalHask (HaskPairFan f1 g1) c)
    goFan f1 g1 c = case evalHaskSpec f1 c of
        Reveal x Refl -> case evalHaskSpec g1 c of
            Reveal y Refl -> Reveal (x, y) Refl
evalHaskSpec HaskLeft = goLeft
  where
    goLeft :: forall {a1} {b1}. foreach (x :: a1) -> Inspect (EvalHask (HaskLeft @a1 @b1) x)
    goLeft x = Reveal (Left x) Refl
evalHaskSpec HaskRight = goRight
  where
    goRight :: forall {a1} {b1}. foreach (y :: b1) -> Inspect (EvalHask (HaskRight @b1 @a1) y)
    goRight y = Reveal (Right y) Refl
evalHaskSpec (HaskEitherFan f g) = goEitherFan f g
  where
    goEitherFan ::
        forall {a1} {b1} {c1}.
        foreach (f1 :: HaskCat a1 c1) ->
        foreach (g1 :: HaskCat b1 c1) ->
        foreach (ex :: Either a1 b1) ->
        Inspect (EvalHask (HaskEitherFan f1 g1) ex)
    goEitherFan f1 _ (Left x) = evalHaskSpec f1 x
    goEitherFan _ g1 (Right y) = evalHaskSpec g1 y
evalHaskSpec HaskToUnit = goUnit
  where
    goUnit :: forall {a1}. foreach (x :: a1) -> Inspect (EvalHask HaskToUnit x)
    goUnit _ = Reveal () Refl
evalHaskSpec HaskAbsurd = goAbsurd
  where
    goAbsurd :: forall {a1}. foreach (v :: Void) -> Inspect (EvalHask (HaskAbsurd @a1) v)
    goAbsurd v = absurd v
evalHaskSpec HaskDupPair = goDup
  where
    goDup :: forall {e1} {a1}. foreach (p :: (e1, a1)) -> Inspect (EvalHask HaskDupPair p)
    goDup (e, x) = Reveal (e, (e, x)) Refl

-- | Evaluate a 'HaskCat' morphism to an ordinary Haskell function.
evalHask :: forall a b. HaskCat a b -> a -> b
evalHask HaskId x = x
evalHask (HaskComp g f) x = evalHask g (evalHask f x)
evalHask (HaskFn fn) x = fn x
evalHask (HaskMapMaybe m) mx = fmapMaybe (evalHask m) mx
evalHask (HaskMapList m) xs = map (evalHask m) xs
evalHask (HaskMapPair m) p = secondPair (evalHask m) p
evalHask (HaskMapEither m) ex = mapRight (evalHask m) ex
evalHask HaskJust x = Just x
evalHask HaskJoinMaybe mmx = joinMaybeVal mmx
evalHask HaskSingleton x = [x]
evalHask HaskConcat xss = concatList xss
evalHask HaskFst (x, _) = x
evalHask HaskSnd (_, y) = y
evalHask (HaskPairFan f g) c = (evalHask f c, evalHask g c)
evalHask HaskLeft x = Left x
evalHask HaskRight y = Right y
evalHask (HaskEitherFan f _) (Left x) = evalHask f x
evalHask (HaskEitherFan _ g) (Right y) = evalHask g y
evalHask HaskToUnit _ = ()
evalHask HaskAbsurd v = absurd v
evalHask HaskDupPair (e, x) = (e, (e, x))

-- | Convert a 'Hask' morphism into a 'HaskCat' morphism.
haskToHaskCat :: forall a b. Hask a b -> HaskCat a b
haskToHaskCat (MkHask f) = HaskFn f

-- | Convert a 'HaskCat' morphism into a 'Hask' morphism.
haskCatToHask :: forall a b. HaskCat a b -> Hask a b
haskCatToHask f = MkHask (evalHask f)

-- | Pointwise propositional equality for 'HaskCat' morphisms.
data HaskCatEq (f :: HaskCat a b) (g :: HaskCat a b) where
    MkHaskCatEq ::
        forall {a} {b} {f :: HaskCat a b} {g :: HaskCat a b}.
        (foreach (x :: a) -> EvalHask f x :~: EvalHask g x) ->
        HaskCatEq f g

type instance CatObj HaskCat a = ()
type instance MorEq HaskCat a b f g = HaskCatEq f g
type instance IdMor HaskCat a = HaskId
type instance CompMor HaskCat a b c g f = HaskComp g f

instance GenCat HaskCat where
    idSpec = Reveal HaskId Refl
    compSpec g f = Reveal (HaskComp g f) Refl
    eqRefl = MkEqMor (MkHaskCatEq (\_ -> Refl))
    eqSym (MkEqMor (MkHaskCatEq e)) = MkEqMor (MkHaskCatEq (\x -> sym (e x)))
    eqTrans (MkEqMor (MkHaskCatEq e1)) (MkEqMor (MkHaskCatEq e2)) =
        MkEqMor (MkHaskCatEq (\x -> trans (e1 x) (e2 x)))
    compCong g1 _ _ f2 (MkEqMor (MkHaskCatEq eg)) (MkEqMor (MkHaskCatEq ef)) =
        MkEqMor
            ( MkHaskCatEq
                ( \x -> case evalHaskSpec f2 x of
                    Reveal y Refl -> trans (cong (\z -> EvalHask g1 z) (ef x)) (eg y)
                )
            )
    idLeftE _ = MkEqMor (MkHaskCatEq (\_ -> Refl))
    idRightE _ = MkEqMor (MkHaskCatEq (\_ -> Refl))
    compAssocE _ _ _ = MkEqMor (MkHaskCatEq (\_ -> Refl))

-- | Categories whose morphisms propagate 'CatObj' constraints between domain and codomain.
class (GenCat hom) => PropagatesObj (hom :: obj -> obj -> Type) where
    -- | Propagate object well-formedness backward from codomain to domain along a morphism.
    domObj ::
        forall {a :: obj} {b :: obj}.
        (CatObj hom b) =>
        hom a b ->
        Dict (CatObj hom a)

    -- | Propagate object well-formedness forward from domain to codomain along a morphism.
    codObj ::
        forall {a :: obj} {b :: obj}.
        (CatObj hom a) =>
        hom a b ->
        Dict (CatObj hom b)

instance PropagatesObj HaskCat where
    domObj _ = Dict
    codObj _ = Dict

type instance CatObj (Discrete @k) a = ()

instance GenCat (Discrete @k) where
    idSpec = Reveal (MkDiscrete Refl) Refl
    compSpec g f = Reveal (compDiscrete g f) Refl
    eqRefl = MkEqMor Refl
    eqSym (MkEqMor e) = MkEqMor (sym e)
    eqTrans (MkEqMor e1) (MkEqMor e2) = MkEqMor (trans e1 e2)
    compCong _ _ _ _ (MkEqMor Refl) (MkEqMor Refl) = MkEqMor Refl
    idLeftE (MkDiscrete Refl) = MkEqMor Refl
    idRightE (MkDiscrete Refl) = MkEqMor Refl
    compAssocE (MkDiscrete Refl) (MkDiscrete Refl) (MkDiscrete Refl) = MkEqMor Refl

instance PropagatesObj (Discrete @k) where
    domObj _ = Dict
    codObj _ = Dict

type instance CatObj (PreorderMor LE) n = ()

instance GenCat (PreorderMor LE) where
    idSpec = Reveal PreId Refl
    compSpec g f = Reveal (compPreorder g f) Refl
    eqRefl = MkEqMor MkThinEq
    eqSym (MkEqMor MkThinEq) = MkEqMor MkThinEq
    eqTrans (MkEqMor MkThinEq) (MkEqMor MkThinEq) = MkEqMor MkThinEq
    compCong _ _ _ _ (MkEqMor MkThinEq) (MkEqMor MkThinEq) = MkEqMor MkThinEq
    idLeftE _ = MkEqMor MkThinEq
    idRightE _ = MkEqMor MkThinEq
    compAssocE _ _ _ = MkEqMor MkThinEq

instance PropagatesObj (PreorderMor LE) where
    domObj _ = Dict
    codObj _ = Dict

-- | Opposite category reversing morphism direction for 'GenCat'.
data OpCat (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) = MkOpCat (hom b a)

-- | Type-level projection of the underlying morphism inside 'OpCat'.
type family UnOpCat (f :: OpCat hom a b) :: hom b a where
    UnOpCat (MkOpCat f) = f

-- | Morphism equivalence lifted to 'OpCat' using 'UnOpCat'.
type OpCatEq ::
    forall {obj}.
    forall (hom :: obj -> obj -> Type) ->
    forall (a :: obj) ->
    forall (b :: obj) ->
    OpCat hom a b -> OpCat hom a b -> Type
data OpCatEq hom a b f g where
    MkOpCatEq ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {f :: OpCat hom a b} {g :: OpCat hom a b}.
        EqMor hom b a (UnOpCat f) (UnOpCat g) ->
        OpCatEq hom a b f g

type instance CatObj (OpCat hom) a = CatObj hom a
type instance MorEq (OpCat hom) a b f g = OpCatEq hom a b f g
type instance IdMor (OpCat hom) a = MkOpCat (IdMor hom a)
type instance CompMor (OpCat hom) a b c g f = MkOpCat (CompMor hom c b a (UnOpCat f) (UnOpCat g))

-- | Unwrap an 'OpCat' morphism into the underlying morphism paired with an equality witness.
unOpCatSpec ::
    forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}.
    foreach (x :: OpCat hom a b) ->
    some (y :: hom b a) | x :~: MkOpCat y
unOpCatSpec (MkOpCat y) = Pair y Refl

opCatCompCong ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj} {c :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (g1 :: OpCat hom b c) ->
    foreach (g2 :: OpCat hom b c) ->
    foreach (f1 :: OpCat hom a b) ->
    foreach (f2 :: OpCat hom a b) ->
    EqMor (OpCat hom) b c g1 g2 ->
    EqMor (OpCat hom) a b f1 f2 ->
    EqMor (OpCat hom) a c (CompMor (OpCat hom) a b c g1 f1) (CompMor (OpCat hom) a b c g2 f2)
opCatCompCong g1 g2 f1 f2 (MkEqMor (MkOpCatEq eqG)) (MkEqMor (MkOpCatEq eqF)) =
    case unOpCatSpec g1 of
        Pair g1' Refl -> case unOpCatSpec g2 of
            Pair g2' Refl -> case unOpCatSpec f1 of
                Pair f1' Refl -> case unOpCatSpec f2 of
                    Pair f2' Refl -> MkEqMor (MkOpCatEq (compCong f1' f2' g1' g2' eqF eqG))

instance (GenCat hom) => GenCat (OpCat hom) where
    idSpec = case idSpec @_ @hom of
        Reveal i Refl -> Reveal (MkOpCat i) Refl
    compSpec (MkOpCat g) (MkOpCat f) = case compSpec @_ @hom f g of
        Reveal fg Refl -> Reveal (MkOpCat fg) Refl
    eqRefl = MkEqMor (MkOpCatEq eqRefl)
    eqSym (MkEqMor (MkOpCatEq e)) = MkEqMor (MkOpCatEq (eqSym e))
    eqTrans (MkEqMor (MkOpCatEq e1)) (MkEqMor (MkOpCatEq e2)) =
        MkEqMor (MkOpCatEq (eqTrans e1 e2))
    compCong = opCatCompCong @hom
    idLeftE (MkOpCat f) = MkEqMor (MkOpCatEq (idRightE f))
    idRightE (MkOpCat f) = MkEqMor (MkOpCatEq (idLeftE f))
    compAssocE (MkOpCat h) (MkOpCat g) (MkOpCat f) =
        MkEqMor (MkOpCatEq (eqSym (compAssocE f g h)))

instance (PropagatesObj hom) => PropagatesObj (OpCat hom) where
    domObj (MkOpCat f) = codObj f
    codObj (MkOpCat f) = domObj f

-- | Object well-formedness for a product category.
type family ProdCatObj (hom1 :: o1 -> o1 -> Type) (hom2 :: o2 -> o2 -> Type) (p :: (o1, o2)) :: Constraint where
    ProdCatObj hom1 hom2 '(a1, a2) = (CatObj hom1 a1, CatObj hom2 a2)

-- | Injective componentwise equivalence helper for 'ProdCat'.
type ProdCatEq ::
    forall {o1} {o2}.
    forall (hom1 :: o1 -> o1 -> Type) ->
    forall (hom2 :: o2 -> o2 -> Type) ->
    forall (p :: (o1, o2)) ->
    forall (q :: (o1, o2)) ->
    ProdCat hom1 hom2 p q -> ProdCat hom1 hom2 p q -> Type
data ProdCatEq hom1 hom2 p q f g where
    MkProdCatEq ::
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
        EqMor hom1 a1 b1 (UnProd1 f) (UnProd1 g) ->
        EqMor hom2 a2 b2 (UnProd2 f) (UnProd2 g) ->
        ProdCatEq hom1 hom2 '(a1, a2) '(b1, b2) f g

type instance CatObj (ProdCat hom1 hom2) p = ProdCatObj hom1 hom2 p

-- ---------------------------------------------------------------------------
-- Categorical isomorphisms in any GenCat
-- ---------------------------------------------------------------------------

-- | Witness that @to@ and @from@ are mutual inverses in a 'GenCat'.
type IsGenCatIso ::
    forall {obj}.
    forall (hom :: obj -> obj -> Type) ->
    forall (a :: obj) ->
    forall (b :: obj) ->
    hom a b -> hom b a -> Type
data IsGenCatIso hom a b to from where
    MkIsGenCatIso ::
        forall {obj} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj} {to :: hom a b} {from :: hom b a}.
        EqMor hom a a (CompMor hom a b a from to) (IdMor hom a) ->
        EqMor hom b b (CompMor hom b a b to from) (IdMor hom b) ->
        IsGenCatIso hom a b to from

-- | Bundled categorical isomorphism between objects @a@ and @b@ in @hom@.
newtype GenCatIso (hom :: obj -> obj -> Type) (a :: obj) (b :: obj) = MkGenCatIso
    { unGenCatIso ::
        some (to :: hom a b) | (some (from :: hom b a) | IsGenCatIso hom a b to from)
    }

-- | Reflexivity of categorical isomorphism in any 'GenCat'.
genCatIsoRefl ::
    forall {obj} (hom :: obj -> obj -> Type) (a :: obj).
    (GenCat hom, CatObj hom a) =>
    GenCatIso hom a a
genCatIsoRefl = case idSpec @_ @hom @a of
    Reveal i Refl -> MkGenCatIso (Pair i (Pair i (MkIsGenCatIso (idLeftE i) (idLeftE i))))

-- | Symmetry of categorical isomorphism in any 'GenCat'.
genCatIsoSym ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj}.
    GenCatIso hom a b -> GenCatIso hom b a
genCatIsoSym (MkGenCatIso (Pair to (Pair from (MkIsGenCatIso l r)))) =
    MkGenCatIso (Pair from (Pair to (MkIsGenCatIso r l)))

-- | Compose two explicit 'IsGenCatIso' witnesses in any 'GenCat'.
isGenCatIsoTrans ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj} {c :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c) =>
    foreach (f :: hom a b) ->
    foreach (fInv :: hom b a) ->
    foreach (g :: hom b c) ->
    foreach (gInv :: hom c b) ->
    IsGenCatIso hom a b f fInv ->
    IsGenCatIso hom b c g gInv ->
    IsGenCatIso hom a c (CompMor hom a b c g f) (CompMor hom c b a fInv gInv)
isGenCatIsoTrans f fInv g gInv (MkIsGenCatIso fl fr) (MkIsGenCatIso gl gr) =
    case compSpec @_ @hom g f of
        Reveal gf Refl -> case compSpec @_ @hom fInv gInv of
            Reveal invGf Refl -> case idSpec @_ @hom @b of
                Reveal idB Refl -> case compSpec @_ @hom gInv g of
                    Reveal gInvG Refl -> case compSpec @_ @hom gInvG f of
                        Reveal gInvGF Refl -> case compSpec @_ @hom gInv gf of
                            Reveal gInvGf Refl -> case compSpec @_ @hom idB f of
                                Reveal idBF Refl ->
                                    let leftLaw =
                                            compAssocE fInv gInv gf
                                                ~== compCongR fInv gInvGf gInvGF (eqSym (compAssocE gInv g f))
                                                ~== compCongR fInv gInvGF idBF (compCongL gInvG idB f gl)
                                                ~== compCongR fInv idBF f (idLeftE f)
                                                ~== fl
                                     in case compSpec @_ @hom f fInv of
                                            Reveal fFInv Refl -> case compSpec @_ @hom fFInv gInv of
                                                Reveal fFInvGInv Refl -> case compSpec @_ @hom f invGf of
                                                    Reveal fInvGf Refl -> case compSpec @_ @hom idB gInv of
                                                        Reveal idBGInv Refl ->
                                                            let rightLaw =
                                                                    compAssocE g f invGf
                                                                        ~== compCongR g fInvGf fFInvGInv (eqSym (compAssocE f fInv gInv))
                                                                        ~== compCongR g fFInvGInv idBGInv (compCongL fFInv idB gInv fr)
                                                                        ~== compCongR g idBGInv gInv (idLeftE gInv)
                                                                        ~== gr
                                                             in MkIsGenCatIso leftLaw rightLaw

-- | Transitivity of categorical isomorphism in any 'GenCat'.
genCatIsoTrans ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj} {c :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b, CatObj hom c) =>
    GenCatIso hom a b ->
    GenCatIso hom b c ->
    GenCatIso hom a c
genCatIsoTrans
    (MkGenCatIso (Pair f (Pair fInv iso1)))
    (MkGenCatIso (Pair g (Pair gInv iso2))) =
        case compSpec @_ @hom g f of
            Reveal gf Refl -> case compSpec @_ @hom fInv gInv of
                Reveal invGf Refl ->
                    MkGenCatIso (Pair gf (Pair invGf (isGenCatIsoTrans @hom f fInv g gInv iso1 iso2)))

-- | Any two inverses of the same morphism are equivalent under 'EqMor'.
genCatIsoUniqueInv ::
    forall {obj} (hom :: obj -> obj -> Type) {a :: obj} {b :: obj}.
    (GenCat hom, CatObj hom a, CatObj hom b) =>
    foreach (f :: hom a b) ->
    foreach (g1 :: hom b a) ->
    foreach (g2 :: hom b a) ->
    IsGenCatIso hom a b f g1 ->
    IsGenCatIso hom a b f g2 ->
    EqMor hom b a g1 g2
genCatIsoUniqueInv f g1 g2 (MkIsGenCatIso l1 _) (MkIsGenCatIso _ r2) =
    case idSpec @_ @hom @b of
        Reveal idB Refl -> case idSpec @_ @hom @a of
            Reveal idA Refl -> case compSpec @_ @hom f g2 of
                Reveal fg2 Refl -> case compSpec @_ @hom g1 f of
                    Reveal g1f Refl ->
                        eqSym (idRightE g1)
                            ~== compCongR g1 idB fg2 (eqSym r2)
                            ~== eqSym (compAssocE g1 f g2)
                            ~== compCongL g1f idA g2 l1
                            ~== idLeftE g2

-- ---------------------------------------------------------------------------
-- General functors C -> D
-- ---------------------------------------------------------------------------

-- | Object mapping of a tagged general functor @f@.
type family FObj (f :: Type) (a :: objC) :: objD

-- | Morphism mapping of a tagged general functor @f@ from @homC@ to @homD@.
type family
    FMap
        (f :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (a :: objC)
        (b :: objC)
        (m :: homC a b) ::
        homD (FObj f a) (FObj f b)

-- | Structural constraint witness attached to a functor tag @f@ for recovering component functors.
type family
    FunctorExtra
        (f :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type) ::
        Constraint

-- | General setoid-enriched functor from @homC@ to @homD@ indexed by tag @f@.
class (GenCat homC, GenCat homD) => GenFunctor (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) where
    -- | Structural constraint witness for inspecting compound functor tags such as 'CompF'.
    fExtraDict :: Dict (FunctorExtra f homC homD)

    -- | Object well-formedness preservation.
    fObjDict :: forall (a :: objC). (CatObj homC a) => Dict (CatObj homD (FObj f a))

    -- | Runtime morphism mapping paired with its type-level 'FMap' witness.
    fMapSpec ::
        forall (a :: objC) (b :: objC).
        (CatObj homC a, CatObj homC b) =>
        foreach (m :: homC a b) ->
        Inspect (FMap f homC homD a b m)

    -- | Functoriality respects morphism equivalence.
    fMapCong ::
        forall {a :: objC} {b :: objC}.
        (CatObj homC a, CatObj homC b) =>
        foreach (m1 :: homC a b) ->
        foreach (m2 :: homC a b) ->
        EqMor homC a b m1 m2 ->
        EqMor homD (FObj f a) (FObj f b) (FMap f homC homD a b m1) (FMap f homC homD a b m2)

    -- | Preservation of identity morphisms.
    fMapId ::
        forall (a :: objC).
        (CatObj homC a) =>
        EqMor
            homD
            (FObj f a)
            (FObj f a)
            (FMap f homC homD a a (IdMor homC a))
            (IdMor homD (FObj f a))

    -- | Preservation of morphism composition.
    fMapComp ::
        forall (a :: objC) (b :: objC) (c :: objC).
        (CatObj homC a, CatObj homC b, CatObj homC c) =>
        foreach (g :: homC b c) ->
        foreach (h :: homC a b) ->
        EqMor
            homD
            (FObj f a)
            (FObj f c)
            (FMap f homC homD a c (CompMor homC a b c g h))
            (CompMor homD (FObj f a) (FObj f b) (FObj f c) (FMap f homC homD b c g) (FMap f homC homD a b h))

-- | Identity functor tag on any category.
data IdF

type instance FObj IdF a = a
type instance FMap IdF hom hom a b m = m
type instance FunctorExtra IdF hom hom = ()

instance (GenCat hom) => GenFunctor IdF hom hom where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec m = Reveal m Refl
    fMapCong _ _ e = e
    fMapId = eqRefl
    fMapComp _ _ = eqRefl

-- | Composite functor tag @G . F@ through intermediate category @homD@.
data CompF (g :: Type) (f :: Type) (homD :: objD -> objD -> Type)

type instance FObj (CompF g f (homD :: objD -> objD -> Type)) (a :: objC) = FObj @objD g (FObj @objC @objD f a)
type instance
    FMap (CompF g f (homD :: objD -> objD -> Type)) (homC :: objC -> objC -> Type) homE a b m =
        FMap g homD homE (FObj @objC @objD f a) (FObj @objC @objD f b) (FMap f homC homD a b m)
type instance FunctorExtra (CompF g f homD) homC homE = (GenFunctor g homD homE, GenFunctor f homC homD)

compFMapCong ::
    forall {objC} {objD} {objE} (g :: Type) (f :: Type)
           (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) (homE :: objE -> objE -> Type)
           {a :: objC} {b :: objC}.
    (GenFunctor g homD homE, GenFunctor f homC homD, CatObj homC a, CatObj homC b) =>
    foreach (m1 :: homC a b) ->
    foreach (m2 :: homC a b) ->
    EqMor homC a b m1 m2 ->
    EqMor homE (FObj (CompF g f homD) a) (FObj (CompF g f homD) b) (FMap (CompF g f homD) homC homE a b m1) (FMap (CompF g f homD) homC homE a b m2)
compFMapCong m1 m2 eqM = case fObjDict @_ @_ @f @homC @homD @a of
    Dict -> case fObjDict @_ @_ @f @homC @homD @b of
        Dict -> case fMapSpec @_ @_ @f @homC @homD m1 of
            Reveal fm1 Refl -> case fMapSpec @_ @_ @f @homC @homD m2 of
                Reveal fm2 Refl ->
                    fMapCong @_ @_ @g @homD @homE fm1 fm2 (fMapCong @_ @_ @f @homC @homD m1 m2 eqM)

instance
    (GenFunctor g homD homE, GenFunctor f homC homD) =>
    GenFunctor (CompF g f homD) homC homE
    where
    fExtraDict = Dict
    fObjDict @a = case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> fObjDict @_ @_ @g @homD @homE @(FObj f a)
    fMapSpec @a @b m = case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @f @homC @homD @b of
            Dict -> case fMapSpec @_ @_ @f @homC @homD m of
                Reveal fm Refl -> fMapSpec @_ @_ @g @homD @homE fm
    fMapCong = compFMapCong @g @f @homC @homD @homE
    fMapId @a = case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @g @homD @homE @(FObj f a) of
            Dict -> case idSpec @_ @homC @a of
                Reveal idC Refl -> case fMapSpec @_ @_ @f @homC @homD idC of
                    Reveal fIdC Refl -> case idSpec @_ @homD @(FObj f a) of
                        Reveal idD Refl ->
                            fMapCong @_ @_ @g @homD @homE fIdC idD (fMapId @_ @_ @f @homC @homD @a)
                                ~== fMapId @_ @_ @g @homD @homE @(FObj f a)
    fMapComp @a @b @c k h = case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @f @homC @homD @b of
            Dict -> case fObjDict @_ @_ @f @homC @homD @c of
                Dict -> case fObjDict @_ @_ @g @homD @homE @(FObj f a) of
                    Dict -> case fObjDict @_ @_ @g @homD @homE @(FObj f c) of
                        Dict -> case compSpec @_ @homC k h of
                            Reveal kh Refl -> case fMapSpec @_ @_ @f @homC @homD kh of
                                Reveal fkh Refl -> case fMapSpec @_ @_ @f @homC @homD k of
                                    Reveal fk Refl -> case fMapSpec @_ @_ @f @homC @homD h of
                                        Reveal fh Refl -> case compSpec @_ @homD fk fh of
                                            Reveal fkfh Refl ->
                                                fMapCong @_ @_ @g @homD @homE fkh fkfh (fMapComp @_ @_ @f @homC @homD k h)
                                                    ~== fMapComp @_ @_ @g @homD @homE fk fh

-- | Opposite functor tag @F^op : C^op -> D^op@.
data OpF (f :: Type)

type instance FObj (OpF f) a = FObj f a
type instance FMap (OpF f) (OpCat homC) (OpCat homD) a b m = MkOpCat (FMap f homC homD b a (UnOpCat m))
type instance FunctorExtra (OpF f) (OpCat homC) (OpCat homD) = GenFunctor f homC homD

opFMapCong ::
    forall {objC} {objD} (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {a :: objC} {b :: objC}.
    (GenFunctor f homC homD, CatObj homC a, CatObj homC b) =>
    foreach (m1 :: OpCat homC a b) ->
    foreach (m2 :: OpCat homC a b) ->
    EqMor (OpCat homC) a b m1 m2 ->
    EqMor (OpCat homD) (FObj f a) (FObj f b) (MkOpCat (FMap f homC homD b a (UnOpCat m1))) (MkOpCat (FMap f homC homD b a (UnOpCat m2)))
opFMapCong m1 m2 (MkEqMor (MkOpCatEq eqM)) =
    case unOpCatSpec m1 of
        Pair u1 Refl -> case unOpCatSpec m2 of
            Pair u2 Refl -> MkEqMor (MkOpCatEq (fMapCong @_ @_ @f @homC @homD u1 u2 eqM))

instance (GenFunctor f homC homD) => GenFunctor (OpF f) (OpCat homC) (OpCat homD) where
    fExtraDict = Dict
    fObjDict @a = fObjDict @_ @_ @f @homC @homD @a
    fMapSpec (MkOpCat m) = case fMapSpec @_ @_ @f @homC @homD m of
        Reveal fm Refl -> Reveal (MkOpCat fm) Refl
    fMapCong = opFMapCong @f @homC @homD
    fMapId @a = MkEqMor (MkOpCatEq (fMapId @_ @_ @f @homC @homD @a))
    fMapComp (MkOpCat k) (MkOpCat h) = MkEqMor (MkOpCatEq (fMapComp @_ @_ @f @homC @homD h k))

-- | Every functor preserves categorical isomorphisms.
functorPreservesIso ::
    forall {objC} {objD} (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {a :: objC} {b :: objC}.
    (GenFunctor f homC homD, CatObj homC a, CatObj homC b) =>
    GenCatIso homC a b ->
    GenCatIso homD (FObj f a) (FObj f b)
functorPreservesIso (MkGenCatIso (Pair to (Pair from (MkIsGenCatIso l r)))) =
    case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @f @homC @homD @b of
            Dict -> case fMapSpec @_ @_ @f @homC @homD to of
                Reveal fTo Refl -> case fMapSpec @_ @_ @f @homC @homD from of
                    Reveal fFrom Refl -> case compSpec @_ @homC from to of
                        Reveal ft Refl -> case compSpec @_ @homC to from of
                            Reveal tf Refl -> case idSpec @_ @homC @a of
                                Reveal idA Refl -> case idSpec @_ @homC @b of
                                    Reveal idB Refl ->
                                        let leftLaw =
                                                eqSym (fMapComp @_ @_ @f @homC @homD from to)
                                                    ~== fMapCong @_ @_ @f @homC @homD ft idA l
                                                    ~== fMapId @_ @_ @f @homC @homD @a
                                            rightLaw =
                                                eqSym (fMapComp @_ @_ @f @homC @homD to from)
                                                    ~== fMapCong @_ @_ @f @homC @homD tf idB r
                                                    ~== fMapId @_ @_ @f @homC @homD @b
                                         in MkGenCatIso (Pair fTo (Pair fFrom (MkIsGenCatIso leftLaw rightLaw)))

-- ---------------------------------------------------------------------------
-- Full, faithful, and essentially surjective predicates
-- ---------------------------------------------------------------------------

-- | Preimage morphism @h@ in @homC@ mapping under functor @f@ to @g@ up to 'EqMor'.
type FullPreimage ::
    forall {objC} {objD}.
    forall (f :: Type) ->
    (objC -> objC -> Type) ->
    forall (homD :: objD -> objD -> Type) ->
    forall (a :: objC) ->
    forall (b :: objC) ->
    homD (FObj f a) (FObj f b) ->
    Type
data FullPreimage f homC homD a b g where
    MkFullPreimage ::
        forall {objC} {objD} {f :: Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}
               {a :: objC} {b :: objC} {g :: homD (FObj f a) (FObj f b)}.
        ( forall r.
          (foreach (h :: homC a b) -> EqMor homD (FObj f a) (FObj f b) (FMap f homC homD a b h) g -> r) ->
          r
        ) ->
        FullPreimage f homC homD a b g

-- | Witness that functor @f@ is full (surjective on hom-setoids).
data IsFull (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) where
    MkIsFull ::
        forall {objC} {objD} {f :: Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type}.
        ( forall (a :: objC) (b :: objC).
          (CatObj homC a, CatObj homC b) =>
          foreach (g :: homD (FObj f a) (FObj f b)) ->
          FullPreimage f homC homD a b g
        ) ->
        IsFull f homC homD

-- | Witness that functor @f@ is faithful (injective on hom-setoids).
data IsFaithful (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) where
    MkIsFaithful ::
        ( forall {a :: objC} {b :: objC}.
          (CatObj homC a, CatObj homC b) =>
          foreach (h1 :: homC a b) ->
          foreach (h2 :: homC a b) ->
          EqMor homD (FObj f a) (FObj f b) (FMap f homC homD a b h1) (FMap f homC homD a b h2) ->
          EqMor homC a b h1 h2
        ) ->
        IsFaithful f homC homD

-- | Witness that functor @f@ is essentially surjective on objects.
data IsEssSurj (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) where
    MkIsEssSurj ::
        ( forall (d :: objD).
          (CatObj homD d) =>
          (forall r. (forall (c :: objC). (CatObj homC c) => GenCatIso homD (FObj f c) d -> r) -> r)
        ) ->
        IsEssSurj f homC homD

-- | Combined witness that functor @f@ is both full and faithful.
data FullAndFaithful (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) = MkFullAndFaithful
    { fafFull :: IsFull f homC homD
    -- ^ Fullness witness.
    , fafFaithful :: IsFaithful f homC homD
    -- ^ Faithfulness witness.
    }

-- | Every full and faithful functor reflects isomorphisms.
fullFaithfulReflectsIso ::
    forall {objC} {objD} (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {a :: objC} {b :: objC}.
    (GenFunctor f homC homD, CatObj homC a, CatObj homC b) =>
    FullAndFaithful f homC homD ->
    foreach (m :: homC a b) ->
    foreach (inv :: homD (FObj f b) (FObj f a)) ->
    IsGenCatIso homD (FObj f a) (FObj f b) (FMap f homC homD a b m) inv ->
    GenCatIso homC a b
fullFaithfulReflectsIso (MkFullAndFaithful (MkIsFull full) (MkIsFaithful faithful)) m inv (MkIsGenCatIso lD rD) =
    case fObjDict @_ @_ @f @homC @homD @a of
        Dict -> case fObjDict @_ @_ @f @homC @homD @b of
            Dict -> case full @b @a inv of
                MkFullPreimage withPre ->
                    withPre
                        ( \mInv eqFInv -> case compSpec @_ @homC mInv m of
                            Reveal mInvM Refl -> case compSpec @_ @homC m mInv of
                                Reveal mMInv Refl -> case idSpec @_ @homC @a of
                                    Reveal idA Refl -> case idSpec @_ @homC @b of
                                        Reveal idB Refl -> case fMapSpec @_ @_ @f @homC @homD m of
                                            Reveal fm Refl -> case fMapSpec @_ @_ @f @homC @homD mInv of
                                                Reveal fmInv Refl ->
                                                    let fLeft =
                                                            fMapComp @_ @_ @f @homC @homD mInv m
                                                                ~== compCongL fmInv inv fm eqFInv
                                                                ~== lD
                                                                ~== eqSym (fMapId @_ @_ @f @homC @homD @a)
                                                        fRight =
                                                            fMapComp @_ @_ @f @homC @homD m mInv
                                                                ~== compCongR fm fmInv inv eqFInv
                                                                ~== rD
                                                                ~== eqSym (fMapId @_ @_ @f @homC @homD @b)
                                                        lC = faithful mInvM idA fLeft
                                                        rC = faithful mMInv idB fRight
                                                     in MkGenCatIso (Pair m (Pair mInv (MkIsGenCatIso lC rC)))
                        )

-- ---------------------------------------------------------------------------
-- General natural transformations, whiskering, and interchange law
-- ---------------------------------------------------------------------------

-- | Component morphism of a tagged general natural transformation @tag : F => G@ at object @a@.
type family
    NtComp
        (tag :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (f :: Type)
        (g :: Type)
        (a :: objC) ::
        homD (FObj f a) (FObj g a)

-- | General natural transformation @tag : F => G@ between functors @homC -> homD@.
data GenNatTrans
    (tag :: Type)
    (homC :: objC -> objC -> Type)
    (homD :: objD -> objD -> Type)
    (f :: Type)
    (g :: Type)
    where
    MkGenNatTrans ::
        forall {objC} {objD} {tag :: Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type}.
        (GenFunctor f homC homD, GenFunctor g homC homD) =>
        (forall (a :: objC). (CatObj homC a) => Inspect (NtComp tag homC homD f g a)) ->
        ( forall (a :: objC) (b :: objC).
          (CatObj homC a, CatObj homC b) =>
          foreach (m :: homC a b) ->
          EqMor
              homD
              (FObj f a)
              (FObj g b)
              (CompMor homD (FObj f a) (FObj f b) (FObj g b) (NtComp tag homC homD f g b) (FMap f homC homD a b m))
              (CompMor homD (FObj f a) (FObj g a) (FObj g b) (FMap g homC homD a b m) (NtComp tag homC homD f g a))
        ) ->
        GenNatTrans tag homC homD f g

-- | Tag for the identity natural transformation @id_F : F => F@.
data IdGenNT

type instance NtComp IdGenNT homC homD f f a = IdMor homD (FObj f a)

-- | Identity natural transformation on any general functor @f@.
idGenNT ::
    forall {objC} {objD} (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type).
    (GenFunctor f homC homD) =>
    GenNatTrans IdGenNT homC homD f f
idGenNT =
    MkGenNatTrans
        (\ @a -> case fObjDict @_ @_ @f @homC @homD @a of Dict -> idSpec @_ @homD @(FObj f a))
        ( \ @a @b m -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> case fObjDict @_ @_ @f @homC @homD @b of
                Dict -> case fMapSpec @_ @_ @f @homC @homD m of
                    Reveal fm Refl -> idLeftE fm ~== eqSym (idRightE fm)
        )

-- | Tag for vertical composition @beta . alpha : F => H@ through @G@.
data VCompGenNT (tBeta :: Type) (tAlpha :: Type) (g :: Type)

type instance
    NtComp (VCompGenNT tBeta tAlpha g) homC homD f h a =
        CompMor
            homD
            (FObj f a)
            (FObj g a)
            (FObj h a)
            (NtComp tBeta homC homD g h a)
            (NtComp tAlpha homC homD f g a)

-- | Vertical composition of two general natural transformations.
vCompGenNT ::
    forall
        {objC}
        {objD}
        (tBeta :: Type)
        (tAlpha :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (f :: Type)
        (g :: Type)
        (h :: Type).
    (GenFunctor f homC homD, GenFunctor g homC homD, GenFunctor h homC homD) =>
    GenNatTrans tBeta homC homD g h ->
    GenNatTrans tAlpha homC homD f g ->
    GenNatTrans (VCompGenNT tBeta tAlpha g) homC homD f h
vCompGenNT (MkGenNatTrans compB natB) (MkGenNatTrans compA natA) =
    MkGenNatTrans
        ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                Dict -> case fObjDict @_ @_ @h @homC @homD @a of
                    Dict -> case compB @a of
                        Reveal ba Refl -> case compA @a of
                            Reveal aa Refl -> compSpec @_ @homD ba aa
        )
        ( \ @a @b m -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> case fObjDict @_ @_ @f @homC @homD @b of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> case fObjDict @_ @_ @g @homC @homD @b of
                        Dict -> case fObjDict @_ @_ @h @homC @homD @a of
                            Dict -> case fObjDict @_ @_ @h @homC @homD @b of
                                Dict -> case compB @b of
                                    Reveal bb Refl -> case compB @a of
                                        Reveal ba Refl -> case compA @b of
                                            Reveal ab Refl -> case compA @a of
                                                Reveal aa Refl -> case fMapSpec @_ @_ @f @homC @homD m of
                                                    Reveal fm Refl -> case fMapSpec @_ @_ @g @homC @homD m of
                                                        Reveal gm Refl -> case fMapSpec @_ @_ @h @homC @homD m of
                                                            Reveal hm Refl -> case compSpec @_ @homD ab fm of
                                                                Reveal abFm Refl -> case compSpec @_ @homD gm aa of
                                                                    Reveal gmAa Refl -> case compSpec @_ @homD bb gm of
                                                                        Reveal bbGm Refl -> case compSpec @_ @homD hm ba of
                                                                            Reveal hmBa Refl ->
                                                                                compAssocE bb ab fm
                                                                                    ~== compCongR bb abFm gmAa (natA m)
                                                                                    ~== eqSym (compAssocE bb gm aa)
                                                                                    ~== compCongL bbGm hmBa aa (natB m)
                                                                                    ~== compAssocE hm ba aa
        )

-- | Tag for left whiskering @K * alpha : K . F => K . G@.
data WhiskerLNT (k :: Type) (tAlpha :: Type) (homD :: objD -> objD -> Type)

type instance
    NtComp (WhiskerLNT k tAlpha homD) homC homE (CompF k f homD) (CompF k g homD) a =
        FMap k homD homE (FObj f a) (FObj g a) (NtComp tAlpha homC homD f g a)

-- | Left whiskering of a natural transformation @alpha : F => G@ by a functor @K : D -> E@.
whiskerL ::
    forall
        {objC}
        {objD}
        {objE}
        (k :: Type)
        (tAlpha :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (homE :: objE -> objE -> Type)
        (f :: Type)
        (g :: Type).
    (GenFunctor k homD homE, GenFunctor f homC homD, GenFunctor g homC homD) =>
    GenNatTrans tAlpha homC homD f g ->
    GenNatTrans (WhiskerLNT k tAlpha homD) homC homE (CompF k f homD) (CompF k g homD)
whiskerL (MkGenNatTrans compA natA) =
    MkGenNatTrans
        ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                Dict -> case compA @a of
                    Reveal aa Refl -> fMapSpec @_ @_ @k @homD @homE aa
        )
        ( \ @a @b m -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> case fObjDict @_ @_ @f @homC @homD @b of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> case fObjDict @_ @_ @g @homC @homD @b of
                        Dict -> case fObjDict @_ @_ @k @homD @homE @(FObj f a) of
                            Dict -> case fObjDict @_ @_ @k @homD @homE @(FObj g b) of
                                Dict -> case compA @b of
                                    Reveal ab Refl -> case compA @a of
                                        Reveal aa Refl -> case fMapSpec @_ @_ @f @homC @homD m of
                                            Reveal fm Refl -> case fMapSpec @_ @_ @g @homC @homD m of
                                                Reveal gm Refl -> case compSpec @_ @homD ab fm of
                                                    Reveal abfm Refl -> case compSpec @_ @homD gm aa of
                                                        Reveal gmaa Refl ->
                                                            eqSym (fMapComp @_ @_ @k @homD @homE ab fm)
                                                                ~== fMapCong @_ @_ @k @homD @homE abfm gmaa (natA m)
                                                                ~== fMapComp @_ @_ @k @homD @homE gm aa
        )

-- | Tag for right whiskering @beta * F : H . F => K . F@.
data WhiskerRNT (tBeta :: Type) (f :: Type) (homD :: objD -> objD -> Type)

type instance
    NtComp (WhiskerRNT tBeta f homD) homC homE (CompF h f homD) (CompF k f homD) a =
        NtComp tBeta homD homE h k (FObj f a)

-- | Right whiskering of a natural transformation @beta : H => K@ by a functor @F : C -> D@.
whiskerR ::
    forall
        {objC}
        {objD}
        {objE}
        (tBeta :: Type)
        (f :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (homE :: objE -> objE -> Type)
        (h :: Type)
        (k :: Type).
    (GenFunctor f homC homD, GenFunctor h homD homE, GenFunctor k homD homE) =>
    GenNatTrans tBeta homD homE h k ->
    GenNatTrans (WhiskerRNT tBeta f homD) homC homE (CompF h f homD) (CompF k f homD)
whiskerR (MkGenNatTrans compB natB) =
    MkGenNatTrans
        ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> compB @(FObj f a)
        )
        ( \ @a @b m -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> case fObjDict @_ @_ @f @homC @homD @b of
                Dict -> case fMapSpec @_ @_ @f @homC @homD m of
                    Reveal fm Refl -> natB fm
        )

-- | Tag for horizontal composition @beta * alpha : H . F => K . G@ via @(beta * G) . (H * alpha)@.
type HCompGenNT tBeta tAlpha h g homD =
    VCompGenNT (WhiskerRNT tBeta g homD) (WhiskerLNT h tAlpha homD) (CompF h g homD)

-- | Horizontal composition of natural transformations @beta : H => K@ and @alpha : F => G@.
hCompGenNT ::
    forall
        {objC}
        {objD}
        {objE}
        (tBeta :: Type)
        (tAlpha :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (homE :: objE -> objE -> Type)
        (f :: Type)
        (g :: Type)
        (h :: Type)
        (k :: Type).
    ( GenFunctor f homC homD
    , GenFunctor g homC homD
    , GenFunctor h homD homE
    , GenFunctor k homD homE
    ) =>
    GenNatTrans tBeta homD homE h k ->
    GenNatTrans tAlpha homC homD f g ->
    GenNatTrans (HCompGenNT tBeta tAlpha h g homD) homC homE (CompF h f homD) (CompF k g homD)
hCompGenNT beta alpha =
    vCompGenNT
        (whiskerR @_ @g @homC @homD @homE @h @k beta)
        (whiskerL @h @_ @homC @homD @homE @f @g alpha)

{- | The interchange law for horizontal and vertical composition of natural
transformations:

@(beta2 . beta1) * (alpha2 . alpha1) == (beta2 * alpha2) . (beta1 * alpha1)@

proved componentwise at every object @a :: objC@.
-}
interchangeLaw ::
    forall
        {objC}
        {objD}
        {objE}
        (tB2 :: Type)
        (tB1 :: Type)
        (tA2 :: Type)
        (tA1 :: Type)
        (homC :: objC -> objC -> Type)
        (homD :: objD -> objD -> Type)
        (homE :: objE -> objE -> Type)
        (f1 :: Type)
        (f2 :: Type)
        (f3 :: Type)
        (g1 :: Type)
        (g2 :: Type)
        (g3 :: Type)
        (a :: objC).
    ( GenFunctor f1 homC homD
    , GenFunctor f2 homC homD
    , GenFunctor f3 homC homD
    , GenFunctor g1 homD homE
    , GenFunctor g2 homD homE
    , GenFunctor g3 homD homE
    , CatObj homC a
    ) =>
    GenNatTrans tB2 homD homE g2 g3 ->
    GenNatTrans tB1 homD homE g1 g2 ->
    GenNatTrans tA2 homC homD f2 f3 ->
    GenNatTrans tA1 homC homD f1 f2 ->
    EqMor
        homE
        (FObj (CompF g1 f1 homD) a)
        (FObj (CompF g3 f3 homD) a)
        (NtComp (HCompGenNT (VCompGenNT tB2 tB1 g2) (VCompGenNT tA2 tA1 f2) g1 f3 homD) homC homE (CompF g1 f1 homD) (CompF g3 f3 homD) a)
        ( NtComp
            (VCompGenNT (HCompGenNT tB2 tA2 g2 f3 homD) (HCompGenNT tB1 tA1 g1 f2 homD) (CompF g2 f2 homD))
            homC
            homE
            (CompF g1 f1 homD)
            (CompF g3 f3 homD)
            a
        )
interchangeLaw (MkGenNatTrans cB2 _) (MkGenNatTrans cB1 natB1) (MkGenNatTrans cA2 _) (MkGenNatTrans cA1 _) =
    case fObjDict @_ @_ @f1 @homC @homD @a of
        Dict -> case fObjDict @_ @_ @f2 @homC @homD @a of
            Dict -> case fObjDict @_ @_ @f3 @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g1 @homD @homE @(FObj f1 a) of
                    Dict -> case fObjDict @_ @_ @g1 @homD @homE @(FObj f2 a) of
                        Dict -> case fObjDict @_ @_ @g1 @homD @homE @(FObj f3 a) of
                            Dict -> case fObjDict @_ @_ @g2 @homD @homE @(FObj f2 a) of
                                Dict -> case fObjDict @_ @_ @g2 @homD @homE @(FObj f3 a) of
                                    Dict -> case fObjDict @_ @_ @g3 @homD @homE @(FObj f3 a) of
                                        Dict -> case cA1 @a of
                                            Reveal a1 Refl -> case cA2 @a of
                                                Reveal a2 Refl -> case cB1 @(FObj f3 a) of
                                                    Reveal b1F3 Refl -> case cB1 @(FObj f2 a) of
                                                        Reveal b1F2 Refl -> case cB2 @(FObj f3 a) of
                                                            Reveal b2F3 Refl -> case compSpec @_ @homD a2 a1 of
                                                                Reveal a21 Refl -> case compSpec @_ @homE b2F3 b1F3 of
                                                                    Reveal b21F3 Refl -> case fMapSpec @_ @_ @g1 @homD @homE a21 of
                                                                        Reveal g1A21 Refl -> case fMapSpec @_ @_ @g1 @homD @homE a2 of
                                                                            Reveal g1A2 Refl -> case fMapSpec @_ @_ @g1 @homD @homE a1 of
                                                                                Reveal g1A1 Refl -> case fMapSpec @_ @_ @g2 @homD @homE a2 of
                                                                                    Reveal g2A2 Refl -> case compSpec @_ @homE g1A2 g1A1 of
                                                                                        Reveal g1A2g1A1 Refl -> case compSpec @_ @homE b1F3 g1A2 of
                                                                                            Reveal b1F3g1A2 Refl -> case compSpec @_ @homE g2A2 b1F2 of
                                                                                                Reveal g2A2b1F2 Refl -> case compSpec @_ @homE b1F3 g1A2g1A1 of
                                                                                                    Reveal b1F3g1A2g1A1 Refl -> case compSpec @_ @homE b1F3g1A2 g1A1 of
                                                                                                        Reveal b1F3g1A2_g1A1 Refl -> case compSpec @_ @homE g2A2b1F2 g1A1 of
                                                                                                            Reveal g2A2b1F2_g1A1 Refl -> case compSpec @_ @homE b1F2 g1A1 of
                                                                                                                Reveal b1F2g1A1 Refl -> case compSpec @_ @homE g2A2 b1F2g1A1 of
                                                                                                                    Reveal g2A2_b1F2g1A1 Refl ->
                                                                                                                        compCongR b21F3 g1A21 g1A2g1A1 (fMapComp @_ @_ @g1 @homD @homE a2 a1)
                                                                                                                            ~== compAssocE b2F3 b1F3 g1A2g1A1
                                                                                                                            ~== compCongR b2F3 b1F3g1A2g1A1 b1F3g1A2_g1A1 (eqSym (compAssocE b1F3 g1A2 g1A1))
                                                                                                                            ~== compCongR b2F3 b1F3g1A2_g1A1 g2A2b1F2_g1A1 (compCongL b1F3g1A2 g2A2b1F2 g1A1 (natB1 a2))
                                                                                                                            ~== compCongR b2F3 g2A2b1F2_g1A1 g2A2_b1F2g1A1 (compAssocE g2A2 b1F2 g1A1)
                                                                                                                            ~== eqSym (compAssocE b2F3 g2A2 b1F2g1A1)

-- ---------------------------------------------------------------------------
-- Natural isomorphisms and equivalence of categories
-- ---------------------------------------------------------------------------

-- | Natural isomorphism pairing mutual-inverse general natural transformations.
data GenNatIso
    (tTo :: Type)
    (tFrom :: Type)
    (homC :: objC -> objC -> Type)
    (homD :: objD -> objD -> Type)
    (f :: Type)
    (g :: Type)
    where
    MkGenNatIso ::
        forall {objC} {objD} {tTo :: Type} {tFrom :: Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type}.
        GenNatTrans tTo homC homD f g ->
        GenNatTrans tFrom homC homD g f ->
        ( forall (a :: objC).
          (CatObj homC a) =>
          IsGenCatIso
              homD
              (FObj f a)
              (FObj g a)
              (NtComp tTo homC homD f g a)
              (NtComp tFrom homC homD g f a)
        ) ->
        GenNatIso tTo tFrom homC homD f g

-- | Reflexivity of natural isomorphism.
natIsoRefl ::
    forall {objC} {objD} (f :: Type) (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type).
    (GenFunctor f homC homD) =>
    GenNatIso IdGenNT IdGenNT homC homD f f
natIsoRefl =
    MkGenNatIso
        (idGenNT @f @homC @homD)
        (idGenNT @f @homC @homD)
        ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> case idSpec @_ @homD @(FObj f a) of
                Reveal i Refl -> MkIsGenCatIso (idLeftE i) (idLeftE i)
        )

-- | Symmetry of natural isomorphism.
natIsoSym ::
    forall {objC} {objD} {tTo :: Type} {tFrom :: Type} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type}.
    GenNatIso tTo tFrom homC homD f g ->
    GenNatIso tFrom tTo homC homD g f
natIsoSym (MkGenNatIso to from isoAt) =
    MkGenNatIso
        from
        to
        ( \ @a -> case isoAt @a of
            MkIsGenCatIso l r -> MkIsGenCatIso r l
        )

-- | Transitivity of natural isomorphism.
natIsoTrans ::
    forall
        {objC}
        {objD}
        {tTo1 :: Type}
        {tFrom1 :: Type}
        {tTo2 :: Type}
        {tFrom2 :: Type}
        {homC :: objC -> objC -> Type}
        {homD :: objD -> objD -> Type}
        {f :: Type}
        {g :: Type}
        {h :: Type}.
    (GenFunctor f homC homD, GenFunctor g homC homD, GenFunctor h homC homD) =>
    GenNatIso tTo1 tFrom1 homC homD f g ->
    GenNatIso tTo2 tFrom2 homC homD g h ->
    GenNatIso (VCompGenNT tTo2 tTo1 g) (VCompGenNT tFrom1 tFrom2 g) homC homD f h
natIsoTrans (MkGenNatIso to1@(MkGenNatTrans cTo1 _) from1@(MkGenNatTrans cFrom1 _) iso1) (MkGenNatIso to2@(MkGenNatTrans cTo2 _) from2@(MkGenNatTrans cFrom2 _) iso2) =
    MkGenNatIso
        (vCompGenNT to2 to1)
        (vCompGenNT from1 from2)
        ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                Dict -> case fObjDict @_ @_ @h @homC @homD @a of
                    Dict -> case cTo1 @a of
                        Reveal t1 Refl -> case cFrom1 @a of
                            Reveal f1 Refl -> case cTo2 @a of
                                Reveal t2 Refl -> case cFrom2 @a of
                                    Reveal f2 Refl ->
                                        isGenCatIsoTrans @homD t1 f1 t2 f2 (iso1 @a) (iso2 @a)
        )

-- | Equivalence of categories between @homC@ and @homD@.
data CatEquiv
    (homC :: objC -> objC -> Type)
    (homD :: objD -> objD -> Type)
    (f :: Type)
    (g :: Type)
    (uTo :: Type)
    (uFrom :: Type)
    (cTo :: Type)
    (cFrom :: Type)
    where
    MkCatEquiv ::
        forall
            {objC}
            {objD}
            {homC :: objC -> objC -> Type}
            {homD :: objD -> objD -> Type}
            {f :: Type}
            {g :: Type}
            {uTo :: Type}
            {uFrom :: Type}
            {cTo :: Type}
            {cFrom :: Type}.
        (GenFunctor f homC homD, GenFunctor g homD homC) =>
        GenNatIso uTo uFrom homC homC IdF (CompF g f homD) ->
        GenNatIso cTo cFrom homD homD (CompF f g homC) IdF ->
        CatEquiv homC homD f g uTo uFrom cTo cFrom

-- ---------------------------------------------------------------------------
-- Functor category [C, D]
-- ---------------------------------------------------------------------------

-- | Morphisms in the functor category @[C, D]@ (natural transformations).
data FunCat
    (homC :: objC -> objC -> Type)
    (homD :: objD -> objD -> Type)
    (f :: Type)
    (g :: Type)
    where
    FunId :: forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} (f :: Type). FunCat homC homD f f
    FunComp ::
        forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type} {h :: Type}.
        FunCat homC homD g h ->
        FunCat homC homD f g ->
        FunCat homC homD f h
    FunBase ::
        forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type} (tag :: Type).
        GenNatTrans tag homC homD f g ->
        FunCat homC homD f g
    FunWhiskerL ::
        forall {objC} {objM} {objD} {homC :: objC -> objC -> Type} {homM :: objM -> objM -> Type} {homD :: objD -> objD -> Type}
               (k :: Type) {f :: Type} {g :: Type}.
        FunCat homC homM f g ->
        FunCat homC homD (CompF k f homM) (CompF k g homM)
    FunWhiskerR ::
        forall {objC} {objM} {objD} {homC :: objC -> objC -> Type} {homM :: objM -> objM -> Type} {homD :: objD -> objD -> Type}
               (k :: Type) {f :: Type} {g :: Type}.
        FunCat homM homD f g ->
        FunCat homC homD (CompF f k homM) (CompF g k homM)

-- | Promotable horizontal composition of functor-category morphisms via whiskering.
type FunHComp
    (beta :: FunCat homD homE h k)
    (alpha :: FunCat homC homD f g) =
    FunComp (FunWhiskerR @g beta) (FunWhiskerL @h alpha)

-- | Left whiskering of a functor-category morphism paired with its 'Inspect' witness.
funWhiskerLSpec ::
    forall {objC} {objM} {objD} {homC :: objC -> objC -> Type} {homM :: objM -> objM -> Type} (homD :: objD -> objD -> Type)
           (k :: Type) {f :: Type} {g :: Type}.
    foreach (alpha :: FunCat homC homM f g) ->
    Inspect (FunWhiskerL @k alpha :: FunCat homC homD (CompF k f homM) (CompF k g homM))
funWhiskerLSpec alpha = Reveal (FunWhiskerL alpha) Refl

-- | Right whiskering of a functor-category morphism paired with its 'Inspect' witness.
funWhiskerRSpec ::
    forall {objC} {objM} {objD} (homC :: objC -> objC -> Type) {homM :: objM -> objM -> Type} {homD :: objD -> objD -> Type}
           (k :: Type) {f :: Type} {g :: Type}.
    foreach (beta :: FunCat homM homD f g) ->
    Inspect (FunWhiskerR @k beta :: FunCat homC homD (CompF f k homM) (CompF g k homM))
funWhiskerRSpec beta = Reveal (FunWhiskerR beta) Refl

-- | Horizontal composition of morphisms in functor categories.
funHComp ::
    forall {objC} {objD} {objE} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {homE :: objE -> objE -> Type}
           {f :: Type} {g :: Type} {h :: Type} {k :: Type}.
    foreach (beta :: FunCat homD homE h k) ->
    foreach (alpha :: FunCat homC homD f g) ->
    Inspect (FunHComp beta alpha)
funHComp beta alpha = case funWhiskerRSpec @homC @g beta of
    Reveal wR Refl -> case funWhiskerLSpec @homE @h alpha of
        Reveal wL Refl -> mkFunComp wR wL
  where
    mkFunComp ::
        forall {f1 :: Type} {g1 :: Type} {h1 :: Type}.
        foreach (b :: FunCat homC homE g1 h1) ->
        foreach (a :: FunCat homC homE f1 g1) ->
        Inspect (FunComp b a)
    mkFunComp b a = Reveal (FunComp b a) Refl

-- | Evaluate a functor-category morphism at object @a :: objC@.
type EvalFunComp ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type}.
    FunCat homC homD f g -> forall (a :: objC) -> homD (FObj f a) (FObj g a)
type family EvalFunComp m a where
    EvalFunComp (FunId @f :: FunCat homC homD f f) a = IdMor homD (FObj f a)
    EvalFunComp (FunComp (beta :: FunCat homC homD g h) (alpha :: FunCat homC homD f g)) a =
        CompMor homD (FObj f a) (FObj g a) (FObj h a) (EvalFunComp beta a) (EvalFunComp alpha a)
    EvalFunComp (FunBase @tag _ :: FunCat homC homD f g) a =
        NtComp tag homC homD f g a
    EvalFunComp (FunWhiskerL @k (alpha :: FunCat homC homM f1 g1) :: FunCat homC homD (CompF k f1 homM) (CompF k g1 homM)) a =
        FMap k homM homD (FObj f1 a) (FObj g1 a) (EvalFunComp alpha a)
    EvalFunComp (FunWhiskerR @k (beta :: FunCat homM homD f1 g1) :: FunCat homC homD (CompF f1 k homM) (CompF g1 k homM)) a =
        EvalFunComp beta (FObj k a)

-- | Propagate 'GenFunctor' well-formedness forward along any 'FunCat' morphism.
funCodObj ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type}.
    Dict (GenFunctor f homC homD) ->
    FunCat homC homD f g ->
    Dict (GenFunctor g homC homD)
funCodObj d FunId = d
funCodObj d (FunComp beta alpha) = funCodObj (funCodObj d alpha) beta
funCodObj _ (FunBase (MkGenNatTrans _ _)) = Dict
funCodObj d (FunWhiskerL alpha) =
    case d of
        Dict -> case fExtraDict @_ @_ @f @homC @homD of
            Dict -> case funCodObj Dict alpha of
                Dict -> Dict
funCodObj d (FunWhiskerR beta) =
    case d of
        Dict -> case fExtraDict @_ @_ @f @homC @homD of
            Dict -> case funCodObj Dict beta of
                Dict -> Dict

-- | Propagate 'GenFunctor' well-formedness backward along any 'FunCat' morphism.
funDomObj ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type}.
    Dict (GenFunctor g homC homD) ->
    FunCat homC homD f g ->
    Dict (GenFunctor f homC homD)
funDomObj d FunId = d
funDomObj d (FunComp beta alpha) = funDomObj (funDomObj d beta) alpha
funDomObj _ (FunBase (MkGenNatTrans _ _)) = Dict
funDomObj d (FunWhiskerL alpha) =
    case d of
        Dict -> case fExtraDict @_ @_ @g @homC @homD of
            Dict -> case funDomObj Dict alpha of
                Dict -> Dict
funDomObj d (FunWhiskerR beta) =
    case d of
        Dict -> case fExtraDict @_ @_ @g @homC @homD of
            Dict -> case funDomObj Dict beta of
                Dict -> Dict

evalFunSpecComp ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {mid :: Type} {g :: Type} (a :: objC).
    (GenCat homD, CatObj homC a) =>
    Dict (GenFunctor f homC homD) ->
    foreach (beta :: FunCat homC homD mid g) ->
    foreach (alpha :: FunCat homC homD f mid) ->
    Inspect (CompMor homD (FObj f a) (FObj mid a) (FObj g a) (EvalFunComp beta a) (EvalFunComp alpha a))
evalFunSpecComp dF beta alpha =
    case dF of
        Dict -> case funCodObj dF alpha of
            dMid@Dict -> case funCodObj dMid beta of
                Dict -> case fObjDict @_ @_ @f @homC @homD @a of
                    Dict -> case fObjDict @_ @_ @mid @homC @homD @a of
                        Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                            Dict -> case evalFunSpecWith @a dMid beta of
                                Reveal rb Refl -> case evalFunSpecWith @a dF alpha of
                                    Reveal ra Refl -> compSpec @_ @homD rb ra

evalFunSpecWhiskerL ::
    forall {objC} {objM} {objD} {homC :: objC -> objC -> Type} {homM :: objM -> objM -> Type} {homD :: objD -> objD -> Type}
           {k :: Type} {f1 :: Type} {g1 :: Type} (a :: objC).
    (GenCat homD, CatObj homC a) =>
    Dict (GenFunctor (CompF k f1 homM) homC homD) ->
    foreach (alpha :: FunCat homC homM f1 g1) ->
    Inspect (FMap k homM homD (FObj f1 a) (FObj g1 a) (EvalFunComp alpha a))
evalFunSpecWhiskerL dF alpha =
    case dF of
        Dict -> case fExtraDict @_ @_ @(CompF k f1 homM) @homC @homD of
            Dict -> case funCodObj Dict alpha of
                Dict -> case fObjDict @_ @_ @f1 @homC @homM @a of
                    Dict -> case fObjDict @_ @_ @g1 @homC @homM @a of
                        Dict -> case evalFunSpecWith @a Dict alpha of
                            Reveal ra Refl -> fMapSpec @_ @_ @k @homM @homD ra

evalFunSpecWhiskerR ::
    forall {objC} {objM} {objD} {homC :: objC -> objC -> Type} {homM :: objM -> objM -> Type} {homD :: objD -> objD -> Type}
           {k :: Type} {f1 :: Type} {g1 :: Type} (a :: objC).
    (GenCat homD, CatObj homC a) =>
    Dict (GenFunctor (CompF f1 k homM) homC homD) ->
    foreach (beta :: FunCat homM homD f1 g1) ->
    Inspect (EvalFunComp beta (FObj k a))
evalFunSpecWhiskerR dF beta =
    case dF of
        Dict -> case fExtraDict @_ @_ @(CompF f1 k homM) @homC @homD of
            Dict -> case fObjDict @_ @_ @k @homC @homM @a of
                Dict -> evalFunSpecWith @(FObj k a) Dict beta

-- | Evaluate a 'FunCat' morphism at an object @a@ given a witness for its source functor.
evalFunSpecWith ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type} (a :: objC).
    (GenCat homD, CatObj homC a) =>
    Dict (GenFunctor f homC homD) ->
    foreach (m :: FunCat homC homD f g) ->
    Inspect (EvalFunComp m a)
evalFunSpecWith dF FunId =
    case dF of
        Dict -> case fObjDict @_ @_ @f @homC @homD @a of
            Dict -> idSpec @_ @homD @(FObj f a)
evalFunSpecWith dF (FunComp beta alpha) = evalFunSpecComp @a dF beta alpha
evalFunSpecWith _ (FunBase (MkGenNatTrans c _)) = c @a
evalFunSpecWith dF (FunWhiskerL alpha) = evalFunSpecWhiskerL @a dF alpha
evalFunSpecWith dF (FunWhiskerR beta) = evalFunSpecWhiskerR @a dF beta

-- | Runtime evaluation of a 'FunCat' morphism at an object @a@, paired with 'Inspect'.
evalFunSpec ::
    forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type} (a :: objC).
    (GenFunctor f homC homD, GenFunctor g homC homD, CatObj homC a) =>
    foreach (m :: FunCat homC homD f g) ->
    Inspect (EvalFunComp m a)
evalFunSpec m = evalFunSpecWith @a Dict m

-- | Pointwise morphism equivalence in the functor category @[C, D]@.
data FunCatEq
    (homC :: objC -> objC -> Type)
    (homD :: objD -> objD -> Type)
    (f :: Type)
    (g :: Type)
    (m1 :: FunCat homC homD f g)
    (m2 :: FunCat homC homD f g)
    where
    MkFunCatEq ::
        forall {objC} {objD} {homC :: objC -> objC -> Type} {homD :: objD -> objD -> Type} {f :: Type} {g :: Type}
               {m1 :: FunCat homC homD f g}
               {m2 :: FunCat homC homD f g}.
        ( forall (a :: objC).
          (CatObj homC a) =>
          EqMor homD (FObj f a) (FObj g a) (EvalFunComp m1 a) (EvalFunComp m2 a)
        ) ->
        FunCatEq homC homD f g m1 m2

type instance CatObj (FunCat homC homD) f = GenFunctor f homC homD
type instance MorEq (FunCat homC homD) f g m1 m2 = FunCatEq homC homD f g m1 m2
type instance IdMor (FunCat homC homD) f = FunId @f
type instance CompMor (FunCat homC homD) f g h beta alpha = FunComp beta alpha

funEqRefl ::
    forall {objC} {objD} (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {f :: Type} {g :: Type} {m :: FunCat homC homD f g}.
    (GenFunctor f homC homD, GenFunctor g homC homD) =>
    EqMor (FunCat homC homD) f g m m
funEqRefl =
    MkEqMor
        ( MkFunCatEq
            ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> eqRefl
            )
        )

funEqSym ::
    forall {objC} {objD} (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {f :: Type} {g :: Type}
           {m1 :: FunCat homC homD f g} {m2 :: FunCat homC homD f g}.
    (GenFunctor f homC homD, GenFunctor g homC homD) =>
    EqMor (FunCat homC homD) f g m1 m2 ->
    EqMor (FunCat homC homD) f g m2 m1
funEqSym (MkEqMor (MkFunCatEq e)) =
    MkEqMor
        ( MkFunCatEq
            ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> eqSym (e @a)
            )
        )

funEqTrans ::
    forall {objC} {objD} (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {f :: Type} {g :: Type}
           {m1 :: FunCat homC homD f g} {m2 :: FunCat homC homD f g} {m3 :: FunCat homC homD f g}.
    (GenFunctor f homC homD, GenFunctor g homC homD) =>
    EqMor (FunCat homC homD) f g m1 m2 ->
    EqMor (FunCat homC homD) f g m2 m3 ->
    EqMor (FunCat homC homD) f g m1 m3
funEqTrans (MkEqMor (MkFunCatEq e1)) (MkEqMor (MkFunCatEq e2)) =
    MkEqMor
        ( MkFunCatEq
            ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> eqTrans (e1 @a) (e2 @a)
            )
        )

funCompCong ::
    forall {objC} {objD} (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {f :: Type} {g :: Type} {h :: Type}.
    (GenFunctor f homC homD, GenFunctor g homC homD, GenFunctor h homC homD) =>
    foreach (b1 :: FunCat homC homD g h) ->
    foreach (b2 :: FunCat homC homD g h) ->
    foreach (a1 :: FunCat homC homD f g) ->
    foreach (a2 :: FunCat homC homD f g) ->
    EqMor (FunCat homC homD) g h b1 b2 ->
    EqMor (FunCat homC homD) f g a1 a2 ->
    EqMor (FunCat homC homD) f h (FunComp b1 a1) (FunComp b2 a2)
funCompCong b1 b2 a1 a2 (MkEqMor (MkFunCatEq eqB)) (MkEqMor (MkFunCatEq eqA)) =
    MkEqMor
        ( MkFunCatEq
            ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> case fObjDict @_ @_ @h @homC @homD @a of
                        Dict -> case evalFunSpec @a b1 of
                            Reveal rb1 Refl -> case evalFunSpec @a b2 of
                                Reveal rb2 Refl -> case evalFunSpec @a a1 of
                                    Reveal ra1 Refl -> case evalFunSpec @a a2 of
                                        Reveal ra2 Refl -> compCong rb1 rb2 ra1 ra2 (eqB @a) (eqA @a)
            )
        )

funIdLeft ::
    forall {objC} {objD} (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {f :: Type} {g :: Type}.
    (GenFunctor f homC homD, GenFunctor g homC homD) =>
    foreach (m :: FunCat homC homD f g) ->
    EqMor (FunCat homC homD) f g (FunComp (FunId @g) m) m
funIdLeft m =
    MkEqMor
        ( MkFunCatEq
            ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> case evalFunSpec @a m of
                        Reveal rm Refl -> idLeftE rm
            )
        )

funIdRight ::
    forall {objC} {objD} (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {f :: Type} {g :: Type}.
    (GenFunctor f homC homD, GenFunctor g homC homD) =>
    foreach (m :: FunCat homC homD f g) ->
    EqMor (FunCat homC homD) f g (FunComp m (FunId @f)) m
funIdRight m =
    MkEqMor
        ( MkFunCatEq
            ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> case evalFunSpec @a m of
                        Reveal rm Refl -> idRightE rm
            )
        )

funCompAssoc ::
    forall {objC} {objD} (homC :: objC -> objC -> Type) (homD :: objD -> objD -> Type) {f :: Type} {g :: Type} {h :: Type} {k :: Type}.
    (GenFunctor f homC homD, GenFunctor g homC homD, GenFunctor h homC homD, GenFunctor k homC homD) =>
    foreach (m3 :: FunCat homC homD h k) ->
    foreach (m2 :: FunCat homC homD g h) ->
    foreach (m1 :: FunCat homC homD f g) ->
    EqMor (FunCat homC homD) f k (FunComp (FunComp m3 m2) m1) (FunComp m3 (FunComp m2 m1))
funCompAssoc m3 m2 m1 =
    MkEqMor
        ( MkFunCatEq
            ( \ @a -> case fObjDict @_ @_ @f @homC @homD @a of
                Dict -> case fObjDict @_ @_ @g @homC @homD @a of
                    Dict -> case fObjDict @_ @_ @h @homC @homD @a of
                        Dict -> case fObjDict @_ @_ @k @homC @homD @a of
                            Dict -> case evalFunSpec @a m3 of
                                Reveal r3 Refl -> case evalFunSpec @a m2 of
                                    Reveal r2 Refl -> case evalFunSpec @a m1 of
                                        Reveal r1 Refl -> compAssocE r3 r2 r1
            )
        )

instance (GenCat homC, GenCat homD) => GenCat (FunCat homC homD) where
    idSpec = Reveal FunId Refl
    compSpec beta alpha = Reveal (FunComp beta alpha) Refl
    eqRefl = funEqRefl @homC @homD
    eqSym = funEqSym @homC @homD
    eqTrans = funEqTrans @homC @homD
    compCong = funCompCong @homC @homD
    idLeftE = funIdLeft @homC @homD
    idRightE = funIdRight @homC @homD
    compAssocE = funCompAssoc @homC @homD

instance (GenCat homC, GenCat homD) => PropagatesObj (FunCat homC homD) where
    domObj = funDomObj Dict
    codObj = funCodObj Dict

-- ---------------------------------------------------------------------------
-- Concrete verified general functors on HaskCat and PreorderMor LE
-- ---------------------------------------------------------------------------

-- | Functor tag for 'Maybe' on 'HaskCat'.
data HaskMaybeF

-- | Lift a 'HaskCat' morphism through 'Maybe'.
maybeHaskMap :: forall a b. HaskCat a b -> HaskCat (Maybe a) (Maybe b)
maybeHaskMap = HaskMapMaybe

type instance FObj HaskMaybeF a = Maybe a
type instance FMap HaskMaybeF HaskCat HaskCat a b m = HaskMapMaybe m
type instance FunctorExtra HaskMaybeF HaskCat HaskCat = ()

maybeMapId :: forall a. foreach (mx :: Maybe a) -> EvalHask (HaskMapMaybe HaskId) mx :~: mx
maybeMapId Nothing = Refl
maybeMapId (Just _) = Refl

maybeMapCong ::
    forall {a} {b} {f1 :: HaskCat a b} {f2 :: HaskCat a b}.
    HaskCatEq f1 f2 ->
    HaskCatEq (HaskMapMaybe f1) (HaskMapMaybe f2)
maybeMapCong (MkHaskCatEq eq) = MkHaskCatEq go
  where
    go :: foreach (mx :: Maybe a) -> EvalHask (HaskMapMaybe f1) mx :~: EvalHask (HaskMapMaybe f2) mx
    go Nothing = Refl
    go (Just x) = cong Just (eq x)

maybeMapComp ::
    forall {a} {b} {c}.
    foreach (g :: HaskCat b c) ->
    foreach (h :: HaskCat a b) ->
    foreach (mx :: Maybe a) ->
    EvalHask (HaskMapMaybe (HaskComp g h)) mx
        :~: EvalHask (HaskComp (HaskMapMaybe g) (HaskMapMaybe h)) mx
maybeMapComp _ _ Nothing = Refl
maybeMapComp _ _ (Just _) = Refl

instance GenFunctor HaskMaybeF HaskCat HaskCat where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec m = Reveal (HaskMapMaybe m) Refl
    fMapCong _ _ (MkEqMor eq) = MkEqMor (maybeMapCong eq)
    fMapId = MkEqMor (MkHaskCatEq maybeMapId)
    fMapComp g h = MkEqMor (MkHaskCatEq (maybeMapComp g h))

-- | Functor tag for ordinary lists '[]' on 'HaskCat'.
data HaskListF

-- | Lift a 'HaskCat' morphism through '[]'.
listHaskMap :: forall a b. HaskCat a b -> HaskCat [a] [b]
listHaskMap = HaskMapList

type instance FObj HaskListF a = [a]
type instance FMap HaskListF HaskCat HaskCat a b m = HaskMapList m
type instance FunctorExtra HaskListF HaskCat HaskCat = ()

listMapId :: forall a. foreach (xs :: [a]) -> EvalHask (HaskMapList HaskId) xs :~: xs
listMapId [] = Refl
listMapId (x : xs) = cong (x :) (listMapId xs)

listMapCong ::
    forall {a} {b} {f1 :: HaskCat a b} {f2 :: HaskCat a b}.
    HaskCatEq f1 f2 ->
    HaskCatEq (HaskMapList f1) (HaskMapList f2)
listMapCong (MkHaskCatEq eq) = MkHaskCatEq go
  where
    go :: foreach (xs :: [a]) -> EvalHask (HaskMapList f1) xs :~: EvalHask (HaskMapList f2) xs
    go [] = Refl
    go (x : xs) = cong2 (:) (eq x) (go xs)

listMapComp ::
    forall {a} {b} {c}.
    foreach (g :: HaskCat b c) ->
    foreach (h :: HaskCat a b) ->
    foreach (xs :: [a]) ->
    EvalHask (HaskMapList (HaskComp g h)) xs
        :~: EvalHask (HaskComp (HaskMapList g) (HaskMapList h)) xs
listMapComp _ _ [] = Refl
listMapComp g h (_ : xs) = cong2 (:) Refl (listMapComp g h xs)

instance GenFunctor HaskListF HaskCat HaskCat where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec m = Reveal (HaskMapList m) Refl
    fMapCong _ _ (MkEqMor eq) = MkEqMor (listMapCong eq)
    fMapId = MkEqMor (MkHaskCatEq listMapId)
    fMapComp g h = MkEqMor (MkHaskCatEq (listMapComp g h))

-- | Functor tag for left product @(e, -)@ on 'HaskCat'.
data HaskPairF (e :: Type)

-- | Lift a 'HaskCat' morphism through @(e, -)@.
pairHaskMap :: forall e a b. HaskCat a b -> HaskCat (e, a) (e, b)
pairHaskMap = HaskMapPair

type instance FObj (HaskPairF e) a = (e, a)
type instance FMap (HaskPairF e) HaskCat HaskCat a b m = HaskMapPair m
type instance FunctorExtra (HaskPairF e) HaskCat HaskCat = ()

pairMapId :: forall e a. foreach (p :: (e, a)) -> EvalHask (HaskMapPair HaskId) p :~: p
pairMapId (_, _) = Refl

pairMapCong ::
    forall {e} {a} {b} {f1 :: HaskCat a b} {f2 :: HaskCat a b}.
    HaskCatEq f1 f2 ->
    HaskCatEq (HaskMapPair @a @b @e f1) (HaskMapPair @a @b @e f2)
pairMapCong (MkHaskCatEq eq) = MkHaskCatEq go
  where
    go :: foreach (p :: (e, a)) -> EvalHask (HaskMapPair f1) p :~: EvalHask (HaskMapPair f2) p
    go (_, x) = cong2 (,) Refl (eq x)

pairMapComp ::
    forall {e} {a} {b} {c}.
    foreach (g :: HaskCat b c) ->
    foreach (h :: HaskCat a b) ->
    foreach (p :: (e, a)) ->
    EvalHask (HaskMapPair (HaskComp g h)) p
        :~: EvalHask (HaskComp (HaskMapPair g) (HaskMapPair h)) p
pairMapComp _ _ (_, _) = Refl

instance GenFunctor (HaskPairF e) HaskCat HaskCat where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec m = Reveal (HaskMapPair m) Refl
    fMapCong _ _ (MkEqMor eq) = MkEqMor (pairMapCong eq)
    fMapId = MkEqMor (MkHaskCatEq pairMapId)
    fMapComp g h = MkEqMor (MkHaskCatEq (pairMapComp g h))

-- | Functor tag for @Either e@ on 'HaskCat'.
data HaskEitherF (e :: Type)

-- | Lift a 'HaskCat' morphism through @Either e@.
eitherHaskMap :: forall e a b. HaskCat a b -> HaskCat (Either e a) (Either e b)
eitherHaskMap = HaskMapEither

type instance FObj (HaskEitherF e) a = Either e a
type instance FMap (HaskEitherF e) HaskCat HaskCat a b m = HaskMapEither m
type instance FunctorExtra (HaskEitherF e) HaskCat HaskCat = ()

eitherMapId :: forall e a. foreach (ex :: Either e a) -> EvalHask (HaskMapEither HaskId) ex :~: ex
eitherMapId (Left _) = Refl
eitherMapId (Right _) = Refl

eitherMapCong ::
    forall {e} {a} {b} {f1 :: HaskCat a b} {f2 :: HaskCat a b}.
    HaskCatEq f1 f2 ->
    HaskCatEq (HaskMapEither @a @b @e f1) (HaskMapEither @a @b @e f2)
eitherMapCong (MkHaskCatEq eq) = MkHaskCatEq go
  where
    go :: foreach (ex :: Either e a) -> EvalHask (HaskMapEither f1) ex :~: EvalHask (HaskMapEither f2) ex
    go (Left _) = Refl
    go (Right x) = cong Right (eq x)

eitherMapComp ::
    forall {e} {a} {b} {c}.
    foreach (g :: HaskCat b c) ->
    foreach (h :: HaskCat a b) ->
    foreach (ex :: Either e a) ->
    EvalHask (HaskMapEither (HaskComp g h)) ex
        :~: EvalHask (HaskComp (HaskMapEither g) (HaskMapEither h)) ex
eitherMapComp _ _ (Left _) = Refl
eitherMapComp _ _ (Right _) = Refl

instance GenFunctor (HaskEitherF e) HaskCat HaskCat where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec m = Reveal (HaskMapEither m) Refl
    fMapCong _ _ (MkEqMor eq) = MkEqMor (eitherMapCong eq)
    fMapId = MkEqMor (MkHaskCatEq eitherMapId)
    fMapComp g h = MkEqMor (MkHaskCatEq (eitherMapComp g h))

-- | Compile-time known Peano natural for runtime construction in indexed functors.
class KnownPeano (n :: Nat) where
    -- | Reify the Peano natural @n@ together with its 'Inspect' equality witness.
    peanoSpec :: Inspect n

instance KnownPeano Zero where
    peanoSpec = Reveal Zero Refl

instance (KnownPeano n) => KnownPeano (Succ n) where
    peanoSpec = case peanoSpec @n of
        Reveal k Refl -> Reveal (Succ k) Refl

-- | Monotone successor functor @Succ@ on the Peano preorder category @PreorderMor LE@.
data NatSuccF

type SuccPre :: forall {m :: Nat} {n :: Nat}. PreorderMor LE m n -> PreorderMor LE (Succ m) (Succ n)
type family SuccPre p where
    SuccPre PreId = PreId
    SuccPre (PreStep mn) = PreStep (LESucc mn)

type instance FObj NatSuccF n = Succ n
type instance FMap NatSuccF (PreorderMor LE) (PreorderMor LE) m n p = SuccPre p
type instance FunctorExtra NatSuccF (PreorderMor LE) (PreorderMor LE) = ()

succPreSpec ::
    forall {m :: Nat} {n :: Nat}.
    foreach (p :: PreorderMor LE m n) ->
    Inspect (SuccPre p)
succPreSpec PreId = Reveal PreId Refl
succPreSpec (PreStep mn) = Reveal (PreStep (LESucc mn)) Refl

instance GenFunctor NatSuccF (PreorderMor LE) (PreorderMor LE) where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec = succPreSpec
    fMapCong _ _ _ = MkEqMor MkThinEq
    fMapId = MkEqMor MkThinEq
    fMapComp _ _ = MkEqMor MkThinEq

-- | Monotone addition functor @plus k@ on the Peano preorder category @PreorderMor LE@.
data NatPlusF (k :: Nat)

type PlusLE :: forall {m :: Nat} {n :: Nat}. forall (k :: Nat) -> LE m n -> LE (plus k m) (plus k n)
type family PlusLE k mn where
    PlusLE Zero mn = mn
    PlusLE (Succ k) mn = LESucc (PlusLE k mn)

type PlusPre :: forall {m :: Nat} {n :: Nat}. forall (k :: Nat) -> PreorderMor LE m n -> PreorderMor LE (plus k m) (plus k n)
type family PlusPre k p where
    PlusPre _ PreId = PreId
    PlusPre k (PreStep mn) = PreStep (PlusLE k mn)

type instance FObj (NatPlusF k) n = plus k n
type instance FMap (NatPlusF k) (PreorderMor LE) (PreorderMor LE) m n p = PlusPre k p
type instance FunctorExtra (NatPlusF k) (PreorderMor LE) (PreorderMor LE) = KnownPeano k

plusLESpec ::
    forall {m :: Nat} {n :: Nat}.
    foreach (k :: Nat) ->
    foreach (mn :: LE m n) ->
    Inspect (PlusLE k mn)
plusLESpec Zero mn = Reveal mn Refl
plusLESpec (Succ k) mn = case plusLESpec k mn of
    Reveal r Refl -> Reveal (LESucc r) Refl

revealPreId :: forall (x :: Nat). Inspect (PreId :: PreorderMor LE x x)
revealPreId = Reveal PreId Refl

plusPreSpec ::
    forall (k :: Nat) {m :: Nat} {n :: Nat}.
    (KnownPeano k) =>
    foreach (p :: PreorderMor LE m n) ->
    Inspect (PlusPre k p)
plusPreSpec PreId = revealPreId
plusPreSpec (PreStep mn) = case peanoSpec @k of
    Reveal kv Refl -> case plusLESpec kv mn of
        Reveal r Refl -> Reveal (PreStep r) Refl

instance (KnownPeano k) => GenFunctor (NatPlusF k) (PreorderMor LE) (PreorderMor LE) where
    fExtraDict = Dict
    fObjDict = Dict
    fMapSpec = plusPreSpec @k
    fMapCong _ _ _ = MkEqMor MkThinEq
    fMapId = MkEqMor MkThinEq
    fMapComp _ _ = MkEqMor MkThinEq
