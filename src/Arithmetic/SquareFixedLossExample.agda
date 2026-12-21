{-# OPTIONS --safe --without-K #-}
-- ℕ counts. charge n is 0 for the empty predecessor and 1 otherwise, the
-- grouping already checked in LinearOverheadExample. For q = 1 the remaining
-- charge is charge 0 = 0, so the comparison returns the input bound.
-- Four letters of a 2-alphabet at exponent 2 cost 1, which is within
-- charge 3 + 2 × charge 1 = 3.
module Arithmetic.SquareFixedLossExample where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _∸_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Properties.CommutativeMonoid.Mult NP.+-0-commutativeMonoid using (_×_)
open import Arithmetic.LinearOverheadExample using (counts; charge; groups)
open import Arithmetic.SquareFixedLoss NP.+-0-commutativeMonoid _≤_
  NP.≤-reflexive NP.≤-trans NP.+-mono-≤

open Wires charge groups

four-size : charge (4 * (2 ^ 2) ∸ 1) ≡ 1
four-size = refl

four-budget : charge 3 + (2 × charge 1) ≡ 3
four-budget = refl

bound : ∀ i → suc i × 2 ≤ (suc i × 2) + charge (4 * (1 ^ suc i) ∸ 1)
bound i = NP.m≤m+n (suc i × 2) (charge (4 * (1 ^ suc i) ∸ 1))

-- q = 1 leaves charge (1 ∸ 1) = 0, so the output stays the input.
compared : 2 ≤ 2 + charge (1 ∸ 1)
compared = fixed-loss counts 1 2 2 bound
