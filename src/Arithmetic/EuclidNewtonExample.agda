{-# OPTIONS --safe --without-K #-}
-- ρ = 3, t = 7: the hexagon length is ℓ = 5 (3-4-5), the half perimeter
-- 2ℓ + 2ρ = 16 exceeds 2t = 14 by 2, and 2·4 = 8 ≤ ρ² = 9.
module Arithmetic.EuclidNewtonExample where

open import Arithmetic.EuclidNewton
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; _≤_; _/_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

nat : ℕ → ℚ
nat n = (+ n) / 1

ρ t ℓ : ℚ
ρ = nat 3
t = nat 7
ℓ = nat 5

pythagoras : ℓ * ℓ ≡ (t - ρ) * (t - ρ) + ρ * ρ
pythagoras = refl

bound : ((ℓ + ℓ) + (ρ + ρ) - (t + t)) * (t - ρ) ≤ ρ * ρ
bound = far-point-excess ρ t ℓ pythagoras

-- The same bound read as an enclosure: 2m(ℓ − m) ≤ s with m = 4, s = 9.
enclosure : (nat 4 + nat 4) * (ℓ - nat 4) ≤ nat 9
enclosure = newton (nat 4) ℓ (nat 9) refl
