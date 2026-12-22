{-# OPTIONS --safe --without-K #-}
-- Arithmetic.SquareSourceBinomial over ℤ. Importing the module is what checks
-- the restriction type
--
--   Restricts (⟨ choose (k · cutoff n + 4, 4) ⟩⊗ power (source C) k)
--             (power (U {q}) k).
--
-- At n = k = 1 the copy count is choose (cutoff 1 + 4, 4) = 210, strictly below
-- the padded count suc (1 · cutoff 1) ^ 4 = 2401 used by
-- SquareSupplyPower.At.composed. Both numbers are the ones already proved in
-- SquareBinomialPowerExample.
--
-- No five-leg action is evaluated here: over ℤ the separation hypothesis Sep
-- forces all pairwise differences to be units, so a list long enough for n = 1
-- does not exist. The example therefore checks types and counts only.
module Arithmetic.SquareSourceBinomialExample where

open import Data.Nat.Base using (suc; _*_; _^_; _+_; _<_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Probability.FixedWeight using (choose)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Arithmetic.SquarePowerRestriction +-*-commutativeRing using (cutoff)
import Arithmetic.SquareSourceBinomial +-*-commutativeRing as SSB

open import Arithmetic.SquareBinomialPowerExample
  using (binomial-value; padded-value; binomial-below-padded)

-- The copy count of the composed source restriction at n = k = 1.
source-copies : choose ((1 * cutoff 1) + 4) 4 ≡ 210
source-copies = binomial-value

-- The count carried by SquareSupplyPower.At.composed at the same n and k.
padded-copies : suc (1 * cutoff 1) ^ 4 ≡ 2401
padded-copies = padded-value

below-padded : 210 < 2401
below-padded = binomial-below-padded
