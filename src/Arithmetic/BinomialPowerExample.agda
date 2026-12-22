{-# OPTIONS --safe --without-K #-}
-- Boundary values of the binomial budget choose (k·h + m, m) used by
-- Arithmetic.BinomialPower.BinomialPowers.restrict-binomial, m the number
-- of non-leading legs (length ds) and h the leading degree.
module Arithmetic.BinomialPowerExample where

open import Data.Nat.Base using (_*_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (choose)
import Arithmetic.BinomialPower

-- k = 0: the budget is one copy, independent of a positive m = 3.
choose-k0 : choose ((0 * 4) + 3) 3 ≡ 1
choose-k0 = refl

-- length ds = 0: the budget is one copy, independent of a positive degree k·h = 6.
choose-m0 : choose ((2 * 3) + 0) 0 ≡ 1
choose-m0 = refl
