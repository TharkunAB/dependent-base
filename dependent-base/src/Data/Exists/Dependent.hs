{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE PatternSynonyms #-}

{- | Compatibility re-export of "GHC.Exists": erased existential packages
('Pack'), constraint pairing ('/\'), witness tokens t'Witness', and elimination
combinators. New code should import "GHC.Exists" directly.
-}
module Data.Exists.Dependent (
    pattern Pack,
    type (/\) (..),
    discardEvidence,
    withEvidence,
    Witness (..),
    withExists,
    mapExists,
    uncurryExists,
) where

import GHC.Exists (
    Witness (..),
    discardEvidence,
    mapExists,
    uncurryExists,
    withEvidence,
    withExists,
    pattern Pack,
    type (/\) (..),
 )
import Prelude ()
