{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.SquareNodeDegree`.
--
-- n = 0 and every label 0: both the assembled exponents and `square-exponent`
-- reduce to 0. `SquareNodeWeights.square-exponent-zero` is the same value,
-- proved from `square-exponent-identity` rather than by computation.
--
-- n = 2, h = 1, v₁ = 0, v₂ = 1, g = 2, k = 2, u₁ = 1, u₂ = 0, g′ = 1.
-- Both truncations are exact, 1 + 2 ≤ 12 and 4 + 0 ≤ 12, and the filter
-- equations hold: 2 + 0 ≡ 1 + 1 and 1 + 1 ≡ 2 + 0. Both sides reduce to 26.
module Arithmetic.SquareNodeDegreeExample where

open import Data.Bool.Base using (true)
open import Data.Nat.Base using (_+_; _*_; _≤ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.SquareFilterExponent using (square-exponent)
open import Arithmetic.SquareNodeDegree using (node-exponent)

------------------------------------------------------------------------
-- n = 0, every label 0.

assembled-zero : node-exponent 0 0 0 0 0 0 0 0 0 ≡ 0
assembled-zero = refl

square-zero : square-exponent 0 0 0 0 0 0 0 0 0 ≡ 0
square-zero = refl

------------------------------------------------------------------------
-- A positive tuple on which both truncated subtractions are exact.

-- h² + 2hv₂ = 1 + 2 ≤ 3n², and k² + 2ku₂ = 4 ≤ 3n².
exact-a′ : (1 * 1 + 2 * 1 * 1 ≤ᵇ 3 * 2 * 2) ≡ true
exact-a′ = refl

exact-b′ : (2 * 2 + 2 * 2 * 0 ≤ᵇ 3 * 2 * 2) ≡ true
exact-b′ = refl

-- g + v₁ ≡ h + v₂ and g′ + u₁ ≡ k + u₂.
filter-a : 2 + 0 ≡ 1 + 1
filter-a = refl

filter-b : 1 + 1 ≡ 2 + 0
filter-b = refl

assembled-positive : node-exponent 2 1 0 1 2 2 1 0 1 ≡ 26
assembled-positive = refl

square-positive : square-exponent 2 1 0 1 2 2 1 0 1 ≡ 26
square-positive = refl
