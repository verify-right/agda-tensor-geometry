{-# OPTIONS --safe --without-K #-}
-- Computed instance of `Arithmetic.SquareMonomials`, over ℚ.
--
-- n = 2, h = 1, v₁ = 1, v₂ = 0, node ℓ = 3, weight ω = 2, degeneration parameter ε = 5.
--   a-entry  = ω · ℓ^(n−h+v₁) · ε^(2hv₁)          = 2 · 3² · 5²
--   a′-entry =     ℓ^(n−v₂)   · ε^(3n²−h²−2hv₂)   =     3² · 5¹¹
-- and the single monomial side, with g = 0:
--   filter-power 2 1 1 0 0 = 4, diagonal-exponent 2 1 1 0 0 = 13,  ω · ℓ⁴ · ε¹³.
-- `monomial` proves the two sides agree; `check` confirms it computes to the same rational.
module Arithmetic.SquareMonomialsExample where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; _*_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.VandermondeInverse +-*-commutativeRing using (pw)
open import Arithmetic.SquareFilterExponent using (filter-power; diagonal-exponent)
open import Arithmetic.SquareMonomials +-*-commutativeRing using (module Diagonal)
open Diagonal 2 1 using (a-entry; a′-entry; monomial)

ω node ε : ℚ
ω = (+ 2) / 1
node = (+ 3) / 1
ε = (+ 5) / 1

-- The exponents the two legs combine into, with no centre contribution (g = 0).
filter-power-example : filter-power 2 1 1 0 0 ≡ 4
filter-power-example = refl

diagonal-exponent-example : diagonal-exponent 2 1 1 0 0 ≡ 13
diagonal-exponent-example = refl

-- Matching entries multiply to the single monomial ω · ℓ⁴ · ε¹³.
check : a-entry ω node ε 1 * a′-entry node ε 0 ≡ ω * pw node 4 * pw ε 13
check = monomial ω node ε 1 0
