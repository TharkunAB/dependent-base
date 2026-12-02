{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

module Main (main) where

import Control.Monad.Chain.Dependent (
    bindDecEither,
    bindDecMaybe,
    bindEitherDep2,
    bindExceptTDep,
    bindMaybeDep2,
    bindSigmaEitherDep,
    bindSigmaMaybeDep,
    decToEither,
    decToMaybe,
    guardEither,
    guardMaybe,
    mapErrorEither,
    noteMaybe,
    withEitherDep,
    withMaybeDep,
    withSigmaMaybeDep,
    (>>=!),
    (>>=?),
 )
import Control.Monad.Lawful.Dependent (
    Identity (..),
    LawfulMonad (..),
    LawfulMonadTrans (..),
    PureFun,
    mSeq,
    runIdentity,
 )
import Control.Monad.Trans.Except.Dependent (
    ExceptT (..),
    ExceptTEq (..),
    catchAssoc,
    catchE,
    catchPure,
    catchThrow,
    decExceptT,
    exceptT,
    guardExceptT,
    hoistEither,
    hoistEitherLeft,
    hoistEitherRight,
    noteExceptJust,
    noteExceptNothing,
    noteExceptT,
    runExceptT,
    throwBind,
    throwE,
    withExceptComp,
    withExceptId,
    withExceptPure,
    withExceptT,
    withExceptThrow,
 )
import Control.Monad.Trans.Identity.Dependent (
    IdentityT (..),
    IdentityTEq (..),
    runIdentityT,
 )
import Control.Monad.Trans.Reader.Dependent (
    ReaderT (..),
    ReaderTEq (..),
    ask,
    askBindDrop,
    askLocal,
    local,
    localComp,
    localId,
    runReaderT,
 )
import Control.Monad.Trans.State.Dependent (
    StateT (..),
    StateTEq (..),
    get,
    getGet,
    getPut,
    modify,
    put,
    putGet,
    putPut,
    runStateT,
 )
import Control.Monad.Trans.Writer.Dependent (
    WriterT (..),
    WriterTEq (..),
    execWriterT,
    listen,
    listenPure,
    listenTell,
    pass,
    passPureId,
    runWriterT,
    tell,
    tellAppend,
    tellMempty,
 )
import Data.Bool.Dependent (not (..))
import Data.Decision (DecEq (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (SomeVec, Vec (..), replicateVec, toListVec)
import Prelude (Bool (..), Either (..), IO, Maybe (..), String, error, id, pure, putStrLn, ($), (&&), (<>), (==))

assertBool :: String -> Bool -> IO ()
assertBool _ True = pure ()
assertBool label False = error ("Assertion failed: " <> label)

type Stack = StateT Nat (ExceptT Bool (ReaderT Nat Identity))

-- | Run a 4-layer stacked computation reading environment, updating state, and catching an error.
runStack :: Stack a -> Nat -> Nat -> Either Bool (a, Nat)
runStack comp st0 env =
    runIdentity (runReaderT (runExceptT (runStateT comp st0)) env)

sampleStack :: Stack Nat
sampleStack =
    mBind (tLift (tLift ask)) $ \env ->
        mBind get $ \st0 ->
            mSeq (put (plus st0 env))
                $ mBind
                    ( tLift
                        ( catchE
                            (mSeq (throwE True) (mPure Zero))
                            (\b -> mPure (case b of True -> Succ Zero; False -> Zero))
                        )
                    )
                $ \delta ->
                    mSeq (modify (plus delta)) get

main :: IO ()
main = do
    let one = Succ Zero
        two = Succ one
        three = Succ two

    -- Base monads: Identity, Maybe, Either
    case ( mLeftId @Identity @Nat @Nat @two @(PureFun Identity Nat)
         , mRightId @Identity @Nat (MkIdentity two)
         , mAssoc @Identity @Nat @Nat @Nat @(PureFun Identity Nat) @(PureFun Identity Nat) (MkIdentity two)
         , mLeftId @Maybe @Nat @Nat @two @(PureFun Maybe Nat)
         , mRightId @Maybe @Nat (Just two)
         , mRightId @Maybe @Nat (Nothing :: Maybe Nat)
         , mLeftId @(Either Bool) @Nat @Nat @two @(PureFun (Either Bool) Nat)
         , mRightId @(Either Bool) @Nat (Left True :: Either Bool Nat)
         , mRightId @(Either Bool) @Nat (Right two :: Either Bool Nat)
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()

    -- IdentityT monad and transformer laws
    let idTComp = MkIdentityT (Just two)
    case ( mLeftId @(IdentityT Maybe) @Nat @Nat @two @(PureFun (IdentityT Maybe) Nat)
         , mRightId @(IdentityT Maybe) @Nat idTComp
         , liftReturn @IdentityT @Maybe @Nat @two
         , liftBind @IdentityT @Maybe @Nat @Nat @(PureFun Maybe Nat) (Just two)
         ) of
        (MkIdentityTEq Refl, MkIdentityTEq Refl, MkIdentityTEq Refl, MkIdentityTEq Refl) -> pure ()
    assertBool "IdentityT run" (runIdentityT (mBind idTComp (\n -> mPure (Succ n))) == Just three)

    -- ReaderT monad, transformer, and Reader algebraic laws
    let rComp :: ReaderT Nat Identity Nat
        rComp = MkReaderT (\env -> MkIdentity (plus env one))
    case ( mLeftId @(ReaderT Nat Identity) @Nat @Nat @two @(PureFun (ReaderT Nat Identity) Nat)
         , mRightId @(ReaderT Nat Identity) @Nat rComp
         , liftReturn @(ReaderT Nat) @Identity @Nat @two
         , liftBind @(ReaderT Nat) @Identity @Nat @Nat @(PureFun Identity Nat) (MkIdentity two)
         , localId @Nat @Identity @Nat @rComp
         , localComp @Nat @Identity @Nat @Succ @Succ @rComp
         , askBindDrop @Nat @Identity @Nat @rComp
         ) of
        ( MkReaderTEq f1
            , MkReaderTEq f2
            , MkReaderTEq f3
            , MkReaderTEq f4
            , MkReaderTEq f5
            , MkReaderTEq f6
            , MkReaderTEq f8
            ) ->
                case (f1 two, f2 two, f3 two, f4 two, f5 two, f6 two, f8 two) of
                    (Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()
    case askLocal @Nat @Identity @Succ of
        MkReaderTEq f7 -> case f7 two of Refl -> pure ()
    assertBool "ReaderT local ask" (runIdentity (runReaderT (local Succ ask) two) == three)

    -- StateT monad, transformer, and Put-Get laws
    let sComp :: StateT Nat Identity Nat
        sComp = MkStateT (\st -> MkIdentity (st, Succ st))
    case ( mLeftId @(StateT Nat Identity) @Nat @Nat @two @(PureFun (StateT Nat Identity) Nat)
         , mRightId @(StateT Nat Identity) @Nat sComp
         , liftReturn @(StateT Nat) @Identity @Nat @two
         , liftBind @(StateT Nat) @Identity @Nat @Nat @(PureFun Identity Nat) (MkIdentity two)
         , putPut @Nat @Identity one two
         , putGet @Nat @Identity two
         , getPut @Nat @Identity
         , getGet @Nat @Identity @Nat @(\a b -> MkStateT (\st -> MkIdentity '(plus a b, st)))
         ) of
        ( MkStateTEq g1
            , MkStateTEq g2
            , MkStateTEq g3
            , MkStateTEq g4
            , MkStateTEq g5
            , MkStateTEq g6
            , MkStateTEq g7
            , MkStateTEq g8
            ) ->
                case (g1 one, g2 one, g3 one, g4 one, g5 one, g6 one, g7 one, g8 one) of
                    (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()
    assertBool
        "StateT put+get"
        (runIdentity (runStateT (mSeq (put two) get) Zero) == (two, two))

    -- ExceptT monad, transformer, and Exception algebraic laws
    let eComp :: ExceptT Bool Identity Nat
        eComp = MkExceptT (MkIdentity (Right two))
    case ( mLeftId @(ExceptT Bool Identity) @Nat @Nat @two @(PureFun (ExceptT Bool Identity) Nat)
         , mRightId @(ExceptT Bool Identity) @Nat eComp
         , liftReturn @(ExceptT Bool) @Identity @Nat @two
         , liftBind @(ExceptT Bool) @Identity @Nat @Nat @(PureFun Identity Nat) (MkIdentity two)
         , throwBind @Bool @Identity @Nat @Nat @(PureFun (ExceptT Bool Identity) Nat) True
         , catchPure @Bool @Identity @Nat @(\_ -> MkExceptT (MkIdentity (Right Zero))) two
         , catchThrow @Bool @Identity @Nat @(\_ -> MkExceptT (MkIdentity (Right one))) True
         , catchAssoc
            @Bool
            @Identity
            @Nat
            @(\_ -> MkExceptT (MkIdentity (Left False)))
            @(\_ -> MkExceptT (MkIdentity (Right three)))
            eComp
         ) of
        ( MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            ) -> pure ()
    -- Structured-error ExceptT laws (withExceptT, noteExceptT, hoistEither)
    case ( withExceptPure @Bool @Bool @Identity @Nat @not two
         , withExceptThrow @Bool @Bool @Identity @Nat @not True
         , withExceptId @Bool @Identity @Nat eComp
         , withExceptComp @Bool @Bool @Bool @Identity @Nat @not @not eComp
         , noteExceptNothing @Bool @Identity @Nat True
         , noteExceptJust @Bool @Identity @Nat True two
         , hoistEitherLeft @Bool @Identity @Nat True
         , hoistEitherRight @Bool @Identity @Nat two
         ) of
        ( MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            , MkExceptTEq Refl
            ) -> pure ()
    assertBool
        "withExceptT/noteExceptT/hoistEither/decExceptT/guardExceptT/exceptT"
        ( runIdentity (runExceptT (withExceptT not (noteExceptT True (Nothing :: Maybe Nat)))) == Left False
            && runIdentity (runExceptT (hoistEither (Right two :: Either Bool Nat))) == Right two
            && runIdentity (runExceptT (decExceptT True (decEq two two))) == Right Refl
            && runIdentity (runExceptT (guardExceptT True False)) == Left True
            && runIdentity (exceptT (\_ -> MkIdentity Zero) (\n -> MkIdentity (Succ n)) eComp) == three
        )

    -- Retained-argument-friendly Maybe / Either / Sigma / Dec / ExceptT chaining
    let maybeChain :: Maybe [Nat]
        maybeChain =
            Just two >>=? \n ->
                Just one >>=? \k ->
                    bindDecMaybe (decEq (plus n k) three) $ \Refl ->
                        Just (toListVec (replicateVec n k))
        eitherChain :: Either String [Nat]
        eitherChain =
            noteMaybe "missing n" (Just two) >>=! \n ->
                noteMaybe "missing k" (Just one) >>=! \k ->
                    bindDecEither "sum mismatch" (decEq (plus n k) three) $ \Refl ->
                        Right (toListVec (replicateVec n k))
        sigmaMaybe :: Maybe (SomeVec Nat)
        sigmaMaybe = Just (Pair two (VCons one (VCons two VNil)))
        sigmaEither :: Either String (SomeVec Nat)
        sigmaEither = Right (Pair two (VCons one (VCons two VNil)))
        exceptChain :: ExceptT String Identity [Nat]
        exceptChain =
            bindExceptTDep (noteExceptT "missing" (Just two)) $ \n ->
                bindExceptTDep (decExceptT "neq" (decEq n two)) $ \Refl ->
                    mPure (toListVec (replicateVec n one))
    assertBool "bindMaybeDep chain" (maybeChain == Just [one, one])
    assertBool "bindMaybeDep2" (bindMaybeDep2 (Just two) (Just one) (\n k -> Just (toListVec (replicateVec n k))) == Just [one, one])
    assertBool "withMaybeDep" (withMaybeDep (Just two) [] (\n -> toListVec (replicateVec n Zero)) == [Zero, Zero])
    assertBool "guardMaybe / decToMaybe" (guardMaybe True == Just () && decToMaybe (decEq two two) == Just Refl)
    assertBool "bindEitherDep chain" (eitherChain == Right [one, one])
    assertBool "bindEitherDep2" (bindEitherDep2 (Right two :: Either String Nat) (Right one) (\n k -> Right (toListVec (replicateVec n k))) == Right [one, one])
    assertBool "withEitherDep / mapErrorEither" (withEitherDep (mapErrorEither (<> "!") (Left "err" :: Either String Nat)) (\e -> e) (\_ -> "") == "err!")
    assertBool "guardEither / decToEither" (guardEither "bad" False == Left "bad" && decToEither "neq" (decEq one two) == Left "neq")
    assertBool "withSigmaMaybeDep" (withSigmaMaybeDep sigmaMaybe [] (\n v -> toListVec (replicateVec n (case v of VCons x _ -> x; VNil -> Zero))) == [one, one])
    assertBool "bindSigmaMaybeDep" (bindSigmaMaybeDep sigmaMaybe (\n v -> Just (toListVec (replicateVec n (case v of VCons x _ -> x; VNil -> Zero)))) == Just [one, one])
    assertBool "bindSigmaEitherDep" (bindSigmaEitherDep sigmaEither (\n v -> Right (toListVec (replicateVec n (case v of VCons x _ -> x; VNil -> Zero)))) == Right [one, one])
    assertBool "bindExceptTDep" (runIdentity (runExceptT exceptChain) == Right [one, one])

    -- 4-layer composed stack: StateT Nat (ExceptT Bool (ReaderT Nat Identity))
    assertBool "4-layer stack execution" (runStack sampleStack one two == Right (Succ three, Succ three))
    case ( mRightId @Stack @Nat sampleStack
         , putGet @Nat @(ExceptT Bool (ReaderT Nat Identity)) two
         , getPut @Nat @(ExceptT Bool (ReaderT Nat Identity))
         ) of
        (MkStateTEq s1, MkStateTEq s2, MkStateTEq s3) ->
            case (s1 one, s2 one, s3 one) of
                (MkExceptTEq (MkReaderTEq r1), MkExceptTEq (MkReaderTEq r2), MkExceptTEq (MkReaderTEq r3)) ->
                    case (r1 two, r2 two, r3 two) of
                        (Refl, Refl, Refl) -> pure ()

    -- WriterT monad, transformer, and Writer algebraic laws
    let nilNat :: [Nat]
        nilNat = []
        l1 :: [Nat]
        l1 = [one]
        l2 :: [Nat]
        l2 = [two]
        l3 :: [Nat]
        l3 = [three]
        wComp :: WriterT [Nat] Identity Nat
        wComp = mSeq (tell l1) (mPure two)
    case ( mLeftId @(WriterT [Nat] Identity) @Nat @Nat @two @(PureFun (WriterT [Nat] Identity) Nat)
         , mRightId @(WriterT [Nat] Identity) @Nat wComp
         , mAssoc
            @(WriterT [Nat] Identity)
            @Nat
            @Nat
            @Nat
            @(PureFun (WriterT [Nat] Identity) Nat)
            @(PureFun (WriterT [Nat] Identity) Nat)
            wComp
         , liftReturn @(WriterT [Nat]) @Identity @Nat @two
         , liftBind @(WriterT [Nat]) @Identity @Nat @Nat @(PureFun Identity Nat) (MkIdentity two)
         , tellMempty @[Nat] @Identity
         , tellAppend @[Nat] @Identity l1 l2
         , listenPure @[Nat] @Identity @Nat @two
         , listenTell @[Nat] @Identity l1
         , passPureId @[Nat] @Identity @Nat @two
         , tellAppend @Nat @Identity one two
         ) of
        ( MkWriterTEq w1
            , MkWriterTEq w2
            , MkWriterTEq w3
            , MkWriterTEq w4
            , MkWriterTEq w5
            , MkWriterTEq w6
            , MkWriterTEq w7
            , MkWriterTEq w8
            , MkWriterTEq w9
            , MkWriterTEq w10
            , MkWriterTEq w11
            ) ->
                case ( w1 nilNat
                     , w2 nilNat
                     , w3 nilNat
                     , w4 nilNat
                     , w5 nilNat
                     , w6 nilNat
                     , w7 l3
                     , w8 l3
                     , w9 l3
                     , w10 l3
                     , w11 three
                     ) of
                    (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()
    assertBool
        "WriterT tell+listen"
        (runIdentity (runWriterT (listen (mSeq (tell l1) (mSeq (tell l2) (mPure three))))) == ((three, [one, two]), [one, two]))
    assertBool
        "WriterT execWriterT"
        (runIdentity (execWriterT (mSeq (tell one) (tell two))) == three)
    assertBool
        "WriterT pass"
        (runIdentity (runWriterT (pass (mSeq (tell l1) (mPure (two, id))))) == (two, [one]))

    -- 5-layer stack with WriterT over Stack
    let wStack :: WriterT [Nat] Stack Nat
        wStack = mSeq (tell l1) (mBind (tLift sampleStack) (\r -> mSeq (tell [r]) (mPure r)))
    assertBool
        "5-layer stack execution"
        (runStack (runWriterT wStack) one two == Right ((Succ three, [one, Succ three]), Succ three))
    case tellAppend @[Nat] @Stack l1 l2 of
        MkWriterTEq wf -> case wf l3 of
            MkStateTEq sf -> case sf one of
                MkExceptTEq (MkReaderTEq rf) -> case rf two of
                    Refl -> pure ()

    putStrLn "dependent-transformers-laws: ok"
