{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.RationalFraction: 3/4 = 3 / 4 and 5 = 5 / 1.
module Arithmetic.RationalFractionExample where

open import Arithmetic.RationalFraction
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_)
open import Data.Rational.Properties using (nonNegative⁻¹)

three-quarters : ℚ
three-quarters = (+ 3) / 4

f : Fraction three-quarters
f = fraction three-quarters (nonNegative⁻¹ three-quarters {{_}})

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Nat.Base using (ℕ)

num-is-3 : Fraction.num f ≡ 3
num-is-3 = refl

den-is-4 : Fraction.den f ≡ 4
den-is-4 = refl
