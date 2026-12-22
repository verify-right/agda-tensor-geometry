{-# OPTIONS --safe --without-K #-}
-- Arithmetic.TwoSitePowerPrice.Price-of-power.×-power over ℕ with its usual
-- order: (3 × 1) ^ 2 = 9 = (3 ^ 2) × 1.
module Arithmetic.TwoSitePowerPriceExample where

open import Data.Nat.Base using (ℕ; _≤_)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Properties.Semiring.Mult NP.+-*-semiring using (_×_)
open import Algebra.Properties.Semiring.Exp NP.+-*-semiring using () renaming (_^_ to _^ᵥ_)
open import Arithmetic.TwoSitePowerPrice using (module Price-of-power)

open Price-of-power NP.+-*-commutativeSemiring _≤_ using (×-power)

check : (3 × 1) ^ᵥ 2 ≡ (3 ℕ.^ 2) × 1
check = ×-power 3 2
