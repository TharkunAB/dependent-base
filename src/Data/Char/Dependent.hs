{-# LANGUAGE DependentTypes #-}

-- | Certified Unicode case mappings. These functions agree with
-- 'Data.Char.toUpper', 'Data.Char.toLower' and 'Data.Char.toTitle', and
-- their bodies can reduce in types. base does not use @-XDependentTypes@,
-- so the functions of "Data.Char" do not reduce in types.
module Data.Char.Dependent (
    toUpper (..),
    toLower (..),
    toTitle (..),
    toSimpleUpperCase (..),
    toSimpleLowerCase (..),
    toSimpleTitleCase (..),
) where

import Data.Char.Dependent.Internal.SimpleLowerCaseMapping (toSimpleLowerCase)
import Data.Char.Dependent.Internal.SimpleTitleCaseMapping (toSimpleTitleCase)
import Data.Char.Dependent.Internal.SimpleUpperCaseMapping (toSimpleUpperCase)
import Prelude (Char)

-- | Convert a letter to the corresponding upper-case letter, if any. Any
-- other character is returned unchanged.
toUpper :: Char -> Char
toUpper = toSimpleUpperCase

-- | Convert a letter to the corresponding lower-case letter, if any. Any
-- other character is returned unchanged.
toLower :: Char -> Char
toLower = toSimpleLowerCase

-- | Convert a letter to the corresponding title-case or upper-case letter,
-- if any. Any other character is returned unchanged.
toTitle :: Char -> Char
toTitle = toSimpleTitleCase
