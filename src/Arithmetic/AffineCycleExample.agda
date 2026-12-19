{-# OPTIONS --safe --without-K #-}
-- Cycle of length 3 with u = (2, −5, 3): cycle sum 0, fixed point x = (0, −2, 3).
module Arithmetic.AffineCycleExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.PairingMonotone using (Σ<)
open import Arithmetic.AffineCycle using (solve; next)

u : ℕ → ℤ
u 0 = + 2
u 1 = - (+ 5)
u 2 = + 3
u _ = + 0

sum0 : Σ< 3 u ≡ + 0
sum0 = refl

-- x p = −Σ_{j<p} u j; the values are 0, −2, 3
x : ℕ → ℤ
x p = - Σ< p u

x₁ : x 1 ≡ - (+ 2)
x₁ = refl
x₂ : x 2 ≡ + 3
x₂ = refl

x₀ : x 0 ≡ + 0
x₀ = refl

-- the fixed-point equation holds: x 2 = x 0 + u 2
closes : x 2 ≡ x (next 2 2) + u 2
closes = refl
