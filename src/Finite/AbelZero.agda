{-# OPTIONS --safe --without-K #-}
-- Equality case of summation by parts (`Finite.Abel`).
--
-- If E ≥ 0, E 0 = E n = 0, g does not increase and Σ_{j<n} g j (E (j+1) − E j) = 0, then every
-- term (g k − g (k+1))·E (k+1) of the Abel sum vanishes; in particular E (k+1) = 0 whenever
-- g (k+1) < g k (k+1 ≤ n). Equivalently: a graded flag attaining equality in
-- `pair-ge-ID` has defect E = 0 at every strict drop of its grades.
module Finite.AbelZero where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_≤_ to _≤ₙ_; _+_ to _+ₙ_)
open import Data.Nat.Properties as ℕP using (m≤m+n; +-comm)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; nonNegative) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties as ℤP using (≤-reflexive; ≤-trans; ≤-antisym; +-mono-≤; *-monoʳ-≤-nonNeg; i≤j⇒0≤j-i; *-zeroˡ; i*j≡0⇒i≡0∨j≡0; i-j≡0⇒i≡j; <⇒≤; ≤-refl)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
import Finite.Abel as A

module _ (g E : ℕ → ℤ) (E0 : E 0 ≡ 0ℤ) (desc : ∀ k → g (suc k) ≤ᶻ g k) (E≥ : ∀ k → 0ℤ ≤ᶻ E (suc k)) where
  open A

  term : ℕ → ℤ
  term k = (g k - g (suc k)) * E (suc k)

  term≥0 : ∀ k → 0ℤ ≤ᶻ term k
  term≥0 n = PE.subst (_≤ᶻ term n) (*-zeroˡ (E (suc n))) mono
    where mono : 0ℤ * E (suc n) ≤ᶻ (g n - g (suc n)) * E (suc n)
          mono = *-monoʳ-≤-nonNeg (E (suc n)) {{nonNegative (E≥ n)}} (i≤j⇒0≤j-i (desc n))

  P-up : ∀ k → P g E k ≤ᶻ P g E (suc k)
  P-up k = ≤-trans (≤-reflexive (PE.sym (ℤP.+-identityʳ (P g E k))))
             (≤-trans (ℤP.+-monoʳ-≤ (P g E k) (term≥0 k)) (≤-reflexive (PE.sym (P-step g E k))))

  P-le : ∀ n k → k ≤ₙ n → P g E k ≤ᶻ P g E n
  P-le zero .zero ℕ.z≤n = ≤-refl
  P-le (suc n) k le with ℕP.<-cmp k (suc n)
  ... | tri< lt _ _ = ≤-trans (P-le n k (ℕP.≤-pred lt)) (P-up n)
  ... | tri≈ _ PE.refl _ = ≤-refl
  ... | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt le)

  -- every Abel term vanishes when the sum is zero
  term-zero : ∀ n → E n ≡ 0ℤ → sumZ n (λ j → g j * (E (suc j) - E j)) ≡ 0ℤ → ∀ k → suc k ≤ₙ n → term k ≡ 0ℤ
  term-zero n En S0 k le =
    PE.trans (PE.sym (ℤP.+-identityˡ (term k))) (PE.trans (PE.cong (λ t → t + term k) (PE.sym Pk)) (PE.trans (PE.sym (P-step g E k)) Pk1))
    where
    Pn : P g E n ≡ 0ℤ
    Pn = PE.trans (PE.cong (λ t → sumZ n (λ j → g j * (E (suc j) - E j)) - g n * t) En) (PE.trans (PE.cong (λ t → t - g n * 0ℤ) S0) (z (g n)))
      where z : ∀ a → 0ℤ - a * 0ℤ ≡ 0ℤ
            z = solve-∀
    Pk1 : P g E (suc k) ≡ 0ℤ
    Pk1 = ≤-antisym (PE.subst (P g E (suc k) ≤ᶻ_) Pn (P-le n (suc k) le)) (P≥0 g E E0 desc E≥ (suc k))
    Pk : P g E k ≡ 0ℤ
    Pk = ≤-antisym (PE.subst (P g E k ≤ᶻ_) Pk1 (P-up k)) (P≥0 g E E0 desc E≥ k)

  -- E vanishes at every strict drop of the grades
  E-zero-at-drop : ∀ n → E n ≡ 0ℤ → sumZ n (λ j → g j * (E (suc j) - E j)) ≡ 0ℤ →
                   ∀ k → suc k ≤ₙ n → g (suc k) <ᶻ g k → E (suc k) ≡ 0ℤ
  E-zero-at-drop n En S0 k le lt =
    -- not a with-abstraction: that normalises the integer product
    [ (λ d → ⊥-elim (ℤP.<-irrefl (PE.sym (i-j≡0⇒i≡j _ _ d)) lt)) , (λ z → z) ]′
      (i*j≡0⇒i≡0∨j≡0 (g k - g (suc k)) (term-zero n En S0 k le))
