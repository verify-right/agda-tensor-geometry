{-# OPTIONS --safe --without-K #-}
-- Arithmetic.SignSplitOver for K = ℚ, with the standard library's order.
module Arithmetic.SignSplit where

open import Arithmetic.RationalOperations using (ℚ-operations)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.SignSplitOver ℚ-domain ℚ-operations public
