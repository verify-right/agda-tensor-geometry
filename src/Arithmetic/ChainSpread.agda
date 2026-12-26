{-# OPTIONS --safe --without-K #-}
-- Arithmetic.ChainSpreadOver for K = ℚ, with the standard library's order,
-- minimum, maximum and absolute value.
module Arithmetic.ChainSpread where

open import Arithmetic.OrderedOperations using (module Laws)
open import Arithmetic.RationalOperations using (ℚ-operations)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.ChainSpreadOver ℚ-domain ℚ-operations public renaming (sumK to sumℚ)
open Laws ℚ-domain ℚ-operations public using (double-inj)
