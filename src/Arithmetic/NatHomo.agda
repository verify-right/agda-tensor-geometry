{-# OPTIONS --safe --without-K #-}
-- The cast natℚ : ℕ → ℚ preserves addition and multiplication.
--
-- natℚ n is the reduced fraction (+ n) / 1. The sum of two such
-- fractions has numerator (+ m) * 1 + (+ n) * 1 and denominator 1,
-- and the product has numerator (+ m) * (+ n) and denominator 1.
-- These are the integers + (m + n) and + (m * n), because the
-- inclusion +_ : ℕ → ℤ preserves both operations
-- (Data.Integer.Properties.pos-+ and pos-*). Dividing by 1 again
-- gives natℚ (m + n) and natℚ (m * n).

module Arithmetic.NatHomo where

open import Arithmetic.NatRational using (natℚ)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Coprimality as C using (1-coprimeTo)
open import Data.Rational.Base using (_+_; _*_; _/_; mkℚ)
open import Data.Rational.Properties using (normalize-coprime)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong; cong₂; module ≡-Reasoning)

import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP

open ≡-Reasoning

private
  -- (+ k) / 1 is already the reduced fraction with denominator 1.
  nat-mk : ∀ k → natℚ k ≡ mkℚ (+ k) 0 (C.sym (1-coprimeTo k))
  nat-mk k = normalize-coprime (C.sym (1-coprimeTo k))

  -- (+ m) * 1 + (+ n) * 1 = + (m + n), as integers.
  num-add : ∀ m n → (+ m) ℤ.* (+ 1) ℤ.+ (+ n) ℤ.* (+ 1) ≡ + (m ℕ.+ n)
  num-add m n = begin
    (+ m) ℤ.* (+ 1) ℤ.+ (+ n) ℤ.* (+ 1)
      ≡⟨ cong₂ ℤ._+_ (ℤP.*-identityʳ (+ m)) (ℤP.*-identityʳ (+ n)) ⟩
    (+ m) ℤ.+ (+ n)
      ≡⟨ sym (ℤP.pos-+ m n) ⟩
    + (m ℕ.+ n) ∎

  -- (+ m) * (+ n) = + (m * n), as integers.
  num-mul : ∀ m n → (+ m) ℤ.* (+ n) ≡ + (m ℕ.* n)
  num-mul m n = sym (ℤP.pos-* m n)

-- natℚ (m + n) = natℚ m + natℚ n. The sum of the reduced fractions
-- is the unreduced sum of numerators over 1.
nat-add : ∀ m n → natℚ (m ℕ.+ n) ≡ natℚ m + natℚ n
nat-add m n = begin
  natℚ (m ℕ.+ n) ≡⟨ sym (cong (_/ 1) (num-add m n)) ⟩
  ((+ m) ℤ.* (+ 1) ℤ.+ (+ n) ℤ.* (+ 1)) / 1
    ≡⟨ sym sum-red ⟩
  mkℚ (+ m) 0 cm + mkℚ (+ n) 0 cn
    ≡⟨ cong₂ _+_ (sym (nat-mk m)) (sym (nat-mk n)) ⟩
  natℚ m + natℚ n ∎
  where
  cm = C.sym (1-coprimeTo m)
  cn = C.sym (1-coprimeTo n)
  sum-red :
    mkℚ (+ m) 0 cm + mkℚ (+ n) 0 cn
      ≡ ((+ m) ℤ.* (+ 1) ℤ.+ (+ n) ℤ.* (+ 1)) / 1
  sum-red = refl

-- natℚ (m * n) = natℚ m * natℚ n. The product of the reduced
-- fractions is the product of the numerators over 1.
nat-mul : ∀ m n → natℚ (m ℕ.* n) ≡ natℚ m * natℚ n
nat-mul m n = begin
  natℚ (m ℕ.* n) ≡⟨ sym (cong (_/ 1) (num-mul m n)) ⟩
  ((+ m) ℤ.* (+ n)) / 1
    ≡⟨ sym prod-red ⟩
  mkℚ (+ m) 0 cm * mkℚ (+ n) 0 cn
    ≡⟨ cong₂ _*_ (sym (nat-mk m)) (sym (nat-mk n)) ⟩
  natℚ m * natℚ n ∎
  where
  cm = C.sym (1-coprimeTo m)
  cn = C.sym (1-coprimeTo n)
  prod-red :
    mkℚ (+ m) 0 cm * mkℚ (+ n) 0 cn
      ≡ ((+ m) ℤ.* (+ n)) / 1
  prod-red = refl
