{-# OPTIONS --safe --without-K #-}
-- On ℤ, pw and the semiring power reduce to the same term at exponent 2,
-- and x² · x³ = x⁵.
module Arithmetic.SquareNodePowersExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ; suc; zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open CommutativeRing +-*-commutativeRing using (semiring; _*_; sym)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Arithmetic.VandermondeInverse +-*-commutativeRing using (pw)
open import Arithmetic.EqualitySelector +-*-commutativeRing using (pw-+)
open import Arithmetic.SquareNodePowers +-*-commutativeRing using (pw-^)

-- Both sides reduce to x · (x · 1).
bridge : ∀ (x : ℤ) → pw x (suc (suc zero)) ≡ x ^ 2
bridge _ = refl

-- The same identity at an arbitrary exponent.
agrees : ∀ (x : ℤ) (n : ℕ) → pw x n ≡ x ^ n
agrees = pw-^

-- Exponents add under multiplication.
added : ∀ (x : ℤ) → pw x 2 * pw x 3 ≡ pw x 5
added x = sym (pw-+ x 2 3)
