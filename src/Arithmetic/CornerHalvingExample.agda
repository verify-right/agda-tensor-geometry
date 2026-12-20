{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.CornerHalving: p00 = 1, p01 = 5, p10 = 2,
-- p11 = 3, t = 1/3. Then Γ = (5+2) - (1+3) = 3, and both sides of the
-- identity reduce, by computation, to the same rational.
module Arithmetic.CornerHalvingExample where

open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; _/_; ½; 1ℚ)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.CornerHalving using (Γ; corner-halving)

p00 p01 p10 p11 t : ℚ
p00 = 1ℚ
p01 = (+ 5) / 1
p10 = (+ 2) / 1
p11 = (+ 3) / 1
t   = (+ 1) / 3

Γ-value : Γ p00 p01 p10 p11 ≡ (+ 3) / 1
Γ-value = refl

check : (½ - t) * (p00 + p11) + t * (p01 + p10) - t * Γ p00 p01 p10 p11 * ½
      ≡ ½ * (p00 + p11) + t * Γ p00 p01 p10 p11 * ½
check = corner-halving p00 p01 p10 p11 t
