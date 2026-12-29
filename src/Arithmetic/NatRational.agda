{-# OPTIONS --safe --without-K #-}
-- The image of a natural number in the rationals.
--
-- natℚ n is the reduced fraction (+ n) / 1. It sends zero to zero and
-- successor to addition of one, and every value is nonnegative. For a
-- fixed rational M the right-scaling law is
--
--   M + natℚ n * M ≡ natℚ (suc n) * M.

module Arithmetic.NatRational where

open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; suc; nonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.Coprimality as C using (1-coprimeTo)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _/_; mkℚ)
open import Data.Rational.Properties
  using ( +-comm; *-identityˡ; *-distribʳ-+
        ; normalize-coprime; normalize-nonNeg; nonNegative⁻¹
        )
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP

open ≡-Reasoning

-- The image of a natural number in ℚ.
natℚ : ℕ → ℚ
natℚ n = (+ n) / 1

private
  -- (+ n) / 1 is already reduced: the denominator is 1.
  nat-mk : ∀ n → natℚ n ≡ mkℚ (+ n) 0 (C.sym (1-coprimeTo n))
  nat-mk n = normalize-coprime (C.sym (1-coprimeTo n))

  -- (+ n) * 1 + 1 * 1 = + (suc n), as integers.
  num-suc : ∀ n → (+ n) ℤ.* (+ 1) ℤ.+ (+ 1) ℤ.* (+ 1) ≡ + suc n
  num-suc n = begin
    (+ n) ℤ.* (+ 1) ℤ.+ (+ 1) ℤ.* (+ 1)
      ≡⟨ cong₂ ℤ._+_ (ℤP.*-identityʳ (+ n)) (ℤP.*-identityʳ (+ 1)) ⟩
    (+ n) ℤ.+ (+ 1)
      ≡⟨ cong +_ (ℕP.+-comm n 1) ⟩
    + suc n ∎

-- Both sides are the fraction with numerator zero.
nat-zero : natℚ 0 ≡ 0ℚ
nat-zero = refl

-- natℚ (suc n) = natℚ n + 1. The sum of the reduced fractions is
-- definitionally the unreduced sum of numerators over 1, and natℚ 1
-- is 1ℚ.
nat-suc : ∀ n → natℚ (suc n) ≡ natℚ n + 1ℚ
nat-suc n = begin
  natℚ (suc n) ≡⟨ sym (cong (_/ 1) (num-suc n)) ⟩
  ((+ n) ℤ.* (+ 1) ℤ.+ (+ 1) ℤ.* (+ 1)) / 1
    ≡⟨ sym (sum-red n) ⟩
  mkℚ (+ n) 0 cₙ + mkℚ (+ 1) 0 c₁
    ≡⟨ cong₂ _+_ (sym (nat-mk n)) (sym (nat-mk 1)) ⟩
  natℚ n + natℚ 1 ∎
  where
  cₙ = C.sym (1-coprimeTo n)
  c₁ = C.sym (1-coprimeTo 1)
  sum-red : ∀ n →
    mkℚ (+ n) 0 (C.sym (1-coprimeTo n)) + mkℚ (+ 1) 0 (C.sym (1-coprimeTo 1))
    ≡ ((+ n) ℤ.* (+ 1) ℤ.+ (+ 1) ℤ.* (+ 1)) / 1
  sum-red _ = refl

-- The reduced form of (+ n) / 1 has numerator + n, so it is nonnegative.
nat-nonneg : ∀ n → 0ℚ ≤ natℚ n
nat-nonneg n = nonNegative⁻¹ (natℚ n) {{normalize-nonNeg n 1 {{nonZero}}}}

-- M + n M = (n + 1) M.
scale-suc : ∀ n M → M + natℚ n * M ≡ natℚ (suc n) * M
scale-suc n M = begin
  M + natℚ n * M
    ≡⟨ cong (_+ (natℚ n * M)) (sym (*-identityˡ M)) ⟩
  1ℚ * M + natℚ n * M
    ≡⟨ sym (*-distribʳ-+ M 1ℚ (natℚ n)) ⟩
  (1ℚ + natℚ n) * M
    ≡⟨ cong (_* M) (sym (trans (nat-suc n) (+-comm (natℚ n) 1ℚ))) ⟩
  natℚ (suc n) * M ∎
