{-# OPTIONS --safe --without-K #-}
-- A star on sites 0..5 with w n = n; t = u = ρ = 1, C₁ = 4, C₂ = 5.
-- saving = −(t+u+ρ)(w C₁ + w C₂) = −27.
module Arithmetic.StarNoSavingExample where

open import Arithmetic.StarNoSaving
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 1ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

w : ℕ → ℚ
w n = (+ n) / 1

saving-27 : saving w 1ℚ 1ℚ 1ℚ 0 1 2 3 4 5 ≡ (-[1+ 26 ] / 1)
saving-27 = refl
