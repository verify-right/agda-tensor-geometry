{-# OPTIONS --safe --without-K #-}
-- Summation by parts in ℤ.
--
-- For E with E 0 = E n = 0 and E k ≥ 0, and grades g that do not increase along k < n,
--     Σ_{j<n} g j · (E (j+1) − E j) = Σ_{k=1}^{n-1} (g (k−1) − g k) · E k ≥ 0.
-- Proof: P(k) = Σ_{j<k} g j (E (j+1) − E j) − g k · E k satisfies P(k+1) − P(k) = (g k − g (k+1)) · E (k+1) ≥ 0
-- and P(0) = −g 0 · E 0 = 0; at k = n the correction g n · E n vanishes.
module Finite.Abel where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; -_; nonNegative) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-reflexive; +-mono-≤; *-monoʳ-≤-nonNeg; i≤j⇒0≤j-i; *-zeroˡ)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ

module _ (g E : ℕ → ℤ) where

  P : ℕ → ℤ
  P k = sumZ k (λ j → g j * (E (suc j) - E j)) - g k * E k

  step-ring : ∀ (s a b ea eb : ℤ) → (s + a * (eb - ea)) - b * eb ≡ (s - a * ea) + (a - b) * eb
  step-ring = solve-∀

  P-step : ∀ k → P (suc k) ≡ P k + (g k - g (suc k)) * E (suc k)
  P-step k = step-ring (sumZ k (λ j → g j * (E (suc j) - E j))) (g k) (g (suc k)) (E k) (E (suc k))

  -- `desc` holds for the indices in play; extend g constantly past the last grade.
  module _ (E0 : E 0 ≡ 0ℤ) (desc : ∀ k → g (suc k) ≤ᶻ g k) (E≥ : ∀ k → 0ℤ ≤ᶻ E (suc k)) where

    P≥0 : ∀ n → 0ℤ ≤ᶻ P n
    P≥0 zero = ≤-reflexive (PE.sym (PE.trans (PE.cong (λ t → 0ℤ - g 0 * t) E0) (z (g 0))))
      where z : ∀ a → 0ℤ - a * 0ℤ ≡ 0ℤ
            z = solve-∀
    P≥0 (suc n) = PE.subst (0ℤ ≤ᶻ_) (PE.sym (P-step n)) (+-mono-≤ (P≥0 n) nonneg)
      where
      nonneg : 0ℤ ≤ᶻ (g n - g (suc n)) * E (suc n)
      mono : 0ℤ * E (suc n) ≤ᶻ (g n - g (suc n)) * E (suc n)
      mono = *-monoʳ-≤-nonNeg (E (suc n)) {{nonNegative (E≥ n)}} (i≤j⇒0≤j-i (desc n))
      nonneg = PE.subst (_≤ᶻ (g n - g (suc n)) * E (suc n)) (*-zeroˡ (E (suc n))) mono

    -- The integrated sum is nonnegative once E vanishes at both ends.
    abel : ∀ n → E n ≡ 0ℤ → 0ℤ ≤ᶻ sumZ n (λ j → g j * (E (suc j) - E j))
    abel n En = PE.subst (0ℤ ≤ᶻ_) (PE.trans (PE.cong (λ t → sumZ n (λ j → g j * (E (suc j) - E j)) - g n * t) En) (r (sumZ n (λ j → g j * (E (suc j) - E j))) (g n))) (P≥0 n)
      where r : ∀ s a → s - a * 0ℤ ≡ s
            r = solve-∀
