{-# OPTIONS --safe --without-K #-}
-- For a nonnegative rational p, the absolute value of the fractional
-- part is strictly less than one:
--     ∣ p − ι ⌊p⌋ ∣ < 1ℚ.
--
-- ⌊p⌋ is `Data.Rational.Base.floor` and ι : ℤ → ℚ is
-- `Arithmetic.IntegerRational.ι`. Write r = p − ι ⌊p⌋. Then
-- 0ℚ ≤ r < 1ℚ by `Arithmetic.FloorRemainder`, and
-- `Data.Rational.Properties.0≤p⇒∣p∣≡p` gives ∣ r ∣ ≡ r because r is
-- nonnegative. The strict inequality transports along that equality.
-- The hypothesis 0ℚ ≤ p is kept.
--
-- Without the absolute value, and without restricting to nonnegative
-- arguments, the same bounds are `Int.fract_nonneg` and
-- `Int.fract_lt_one` (mathlib, `Mathlib.Algebra.Order.Floor.Ring`).
-- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Floor/Ring.html
module Arithmetic.FloorAbs where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _-_; _≤_; _<_; ∣_∣; floor)
open import Data.Rational.Properties using (0≤p⇒∣p∣≡p)
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.FloorRemainder using (rem-nonneg; rem-lt1)

-- ∣ p − ι ⌊p⌋ ∣ < 1ℚ.
rem-abs : ∀ p → 0ℚ ≤ p → ∣ p - ι (floor p) ∣ < 1ℚ
rem-abs p 0≤p =
  subst (λ z → z < 1ℚ) (sym (0≤p⇒∣p∣≡p (rem-nonneg p 0≤p)))
    (rem-lt1 p 0≤p)
