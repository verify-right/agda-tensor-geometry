{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{i<n} f i of natural numbers: laws, monotonicity, and vanishing exactly when every term vanishes.
module Finite.SumN where

open import Algebra.BoundedSum using (IsSum; related; module CommutativeLaws)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_)
open import Data.Nat.Properties
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂)

sumN : ℕ → (ℕ → ℕ) → ℕ
sumN zero    f = 0
sumN (suc n) f = sumN n f + f n

ℕ+ = CommutativeMonoid.monoid +-0-commutativeMonoid

sumN-rules : IsSum ℕ+ sumN
sumN-rules = record { at-zero = λ f → refl ; at-suc = λ n f → refl }

open CommutativeLaws +-0-commutativeMonoid sumN-rules public using ()
  renaming (cong to sumN-cong; vanishes to sumN-zeros; ∙-homo to sumN-add; swap to sumN-swap; head to sumN-head)

sumN-mono : ∀ n {f g} → (∀ i → i < n → f i ≤ g i) → sumN n f ≤ sumN n g
sumN-mono = related ℕ+ ℕ+ sumN-rules sumN-rules _≤_ (λ e e′ → subst₂ _≤_ (sym e) (sym e′)) ≤-refl +-mono-≤

-- Each term is at most the sum.
sumN-term≤ : ∀ n f i → i < n → f i ≤ sumN n f
sumN-term≤ (suc n) f i i<1+n with m<1+n⇒m<n∨m≡n i<1+n
... | inj₁ i<n  = ≤-trans (sumN-term≤ n f i i<n) (m≤m+n _ (f n))
... | inj₂ refl = m≤n+m (f n) _

sumN-zero⇒ : ∀ n f → sumN n f ≡ 0 → ∀ i → i < n → f i ≡ 0
sumN-zero⇒ n f e i i<n = n≤0⇒n≡0 (subst (f i ≤_) e (sumN-term≤ n f i i<n))
