{-# OPTIONS --safe --without-K #-}
-- A nonnegative rational lies in the half-open interval of its floor.
--
-- For p : ℚ with 0 ≤ p, and ⌊p⌋ = `Data.Rational.Base.floor` p,
--     ι ⌊p⌋ ≤ p < ι ⌊p⌋ + 1
-- where ι : ℤ → ℚ is the embedding z ↦ z/1 (`Arithmetic.IntegerRational`).
--
-- Floor sends p = n / d, with d = ↧ p > 0, to the quotient ⌊n / d⌋.
-- Euclidean division (`Data.Integer.DivMod.[n/d]*d≤n` and
-- `n<s[n/ℕd]*d`) gives ⌊n/d⌋ · d ≤ n < (⌊n/d⌋ + 1) · d. Comparing
-- those products in the unnormalised rationals divides by d.
-- The same comparison holds for a negative rational; the two
-- statements below keep the hypothesis 0 ≤ p.
--
-- Classical counterparts: `Int.floor_le` and `Int.lt_floor_add_one`
-- (mathlib, `Mathlib.Algebra.Order.Floor.Ring`).
module Arithmetic.FloorBound where

open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.DivMod using ([n/d]*d≤n; n<s[n/ℕd]*d; div-pos-is-/ℕ)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; floor; ↥_; ↧_; ↧ₙ_; toℚᵘ)
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised.Base as U
import Data.Rational.Unnormalised.Properties as UP
open import Relation.Binary.PropositionalEquality using (_≡_; subst; subst₂; cong; sym; trans)
open import Arithmetic.IntegerRational using (ι; +-homo)

private
  -- toℚᵘ (ι z) ≃ z / 1.
  ι≃ : ∀ z → toℚᵘ (ι z) U.≃ U.mkℚᵘ z 0
  ι≃ z = QP.toℚᵘ-fromℚᵘ (U.mkℚᵘ z 0)

-- ι ⌊p⌋ ≤ p.
floor-below : ∀ p → 0ℚ ≤ p → ι (floor p) ≤ p
floor-below p@record{} _ =
  QP.toℚᵘ-cancel-≤ (UP.≤-respˡ-≃ (UP.≃-sym (ι≃ (floor p)))
    (U.*≤* (subst (floor p ℤ.* ↧ p ℤ.≤_) (sym (ℤP.*-identityʳ (↥ p)))
      ([n/d]*d≤n (↥ p) (↧ p)))))

-- p < ι ⌊p⌋ + 1. The division bound is n < (⌊n/d⌋ + 1) · d; adding 1
-- on ℤ and on ℚ agrees by `+-homo`.
floor-gap : ∀ p → 0ℚ ≤ p → p < ι (floor p) + 1ℚ
floor-gap p@record{} _ =
  subst (p <_) (+-homo (floor p) (+ 1))
    (QP.toℚᵘ-cancel-< (UP.<-respʳ-≃ (UP.≃-sym (ι≃ (floor p ℤ.+ + 1))) (U.*<* key)))
  where
  eq : ℤ.suc (↥ p ℤ./ℕ ↧ₙ p) ℤ.* ↧ p ≡ (floor p ℤ.+ + 1) ℤ.* ↧ p
  eq = cong (ℤ._* ↧ p) (trans (cong ℤ.suc (sym (div-pos-is-/ℕ (↥ p) (↧ₙ p)))) (ℤP.+-comm (+ 1) (floor p)))
  key : ↥ p ℤ.* + 1 ℤ.< (floor p ℤ.+ + 1) ℤ.* ↧ p
  key = subst₂ ℤ._<_ (sym (ℤP.*-identityʳ (↥ p))) eq (n<s[n/ℕd]*d (↥ p) (↧ₙ p))
