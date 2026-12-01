{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}

module Main (main) where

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
    runExceptT,
    throwBind,
    throwE,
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
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude (Bool (..), Either (..), IO, Maybe (..), String, error, pure, putStrLn, ($), (<>), (==))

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
    case ( mLeftId @Identity @Nat @Nat @(PureFun Identity Nat) two
         , mRightId @Identity @Nat (MkIdentity two)
         , mAssoc @Identity @Nat @Nat @Nat @(PureFun Identity Nat) @(PureFun Identity Nat) (MkIdentity two)
         , mLeftId @Maybe @Nat @Nat @(PureFun Maybe Nat) two
         , mRightId @Maybe @Nat (Just two)
         , mRightId @Maybe @Nat (Nothing :: Maybe Nat)
         , mLeftId @(Either Bool) @Nat @Nat @(PureFun (Either Bool) Nat) two
         , mRightId @(Either Bool) @Nat (Left True :: Either Bool Nat)
         , mRightId @(Either Bool) @Nat (Right two :: Either Bool Nat)
         ) of
        (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> pure ()

    -- IdentityT monad and transformer laws
    let idTComp = MkIdentityT (Just two)
    case ( mLeftId @(IdentityT Maybe) @Nat @Nat @(PureFun (IdentityT Maybe) Nat) two
         , mRightId @(IdentityT Maybe) @Nat idTComp
         , liftReturn @IdentityT @Maybe @Nat two
         , liftBind @IdentityT @Maybe @Nat @Nat @(PureFun Maybe Nat) (Just two)
         ) of
        (MkIdentityTEq Refl, MkIdentityTEq Refl, MkIdentityTEq Refl, MkIdentityTEq Refl) -> pure ()
    assertBool "IdentityT run" (runIdentityT (mBind idTComp (\n -> mPure (Succ n))) == Just three)

    -- ReaderT monad, transformer, and Reader algebraic laws
    let rComp :: ReaderT Nat Identity Nat
        rComp = MkReaderT (\env -> MkIdentity (plus env one))
    case ( mLeftId @(ReaderT Nat Identity) @Nat @Nat @(PureFun (ReaderT Nat Identity) Nat) two
         , mRightId @(ReaderT Nat Identity) @Nat rComp
         , liftReturn @(ReaderT Nat) @Identity @Nat two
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
    case ( mLeftId @(StateT Nat Identity) @Nat @Nat @(PureFun (StateT Nat Identity) Nat) two
         , mRightId @(StateT Nat Identity) @Nat sComp
         , liftReturn @(StateT Nat) @Identity @Nat two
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
    case ( mLeftId @(ExceptT Bool Identity) @Nat @Nat @(PureFun (ExceptT Bool Identity) Nat) two
         , mRightId @(ExceptT Bool Identity) @Nat eComp
         , liftReturn @(ExceptT Bool) @Identity @Nat two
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

    putStrLn "dependent-transformers-laws: ok"
