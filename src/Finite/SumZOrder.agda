{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{i<n} f i in ℤ and the order: monotonicity, nonnegative sums, and the embedding of ℕ.
-- A sum of nonnegative terms is zero only if every term is zero (`sumZ-zero⇒`).
module Finite.SumZOrder where

open import Algebra.BoundedSum using (related; hom; module Laws)
open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ₙ_)
open import Data.Nat.Properties using (m<n⇒m<1+n; n<1+n; m<1+n⇒m<n∨m≡n)
open import Data.Integer.Base using (ℤ; +_; _+_; 0ℤ; _≤_)
open import Data.Integer.Properties
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst; subst₂)
open import Finite.SumN using (sumN; sumN-rules; ℕ+)
open import Finite.SumZ using (sumZ; sumZ-rules; ℤ+)

open Laws ℤ+ sumZ-rules public using () renaming (vanishes to sumZ-zeros; single to sumZ-single)

sumZ-mono : ∀ n {f g : ℕ → ℤ} → (∀ i → i <ₙ n → f i ≤ g i) → sumZ n f ≤ sumZ n g
sumZ-mono = related ℤ+ ℤ+ sumZ-rules sumZ-rules _≤_ (λ e e′ → subst₂ _≤_ (sym e) (sym e′)) ≤-refl +-mono-≤

sumZ-nonneg : ∀ n (f : ℕ → ℤ) → (∀ i → i <ₙ n → 0ℤ ≤ f i) → 0ℤ ≤ sumZ n f
sumZ-nonneg n f h = subst (_≤ sumZ n f) (sumZ-zeros n (λ _ _ → refl)) (sumZ-mono n h)

-- Each term of a sum of nonnegative terms is at most the sum.
sumZ-term≤ : ∀ n (f : ℕ → ℤ) → (∀ i → i <ₙ n → 0ℤ ≤ f i) → ∀ i → i <ₙ n → f i ≤ sumZ n f
sumZ-term≤ (suc n) f h i i<1+n with m<1+n⇒m<n∨m≡n i<1+n
... | inj₁ i<n  = subst (_≤ sumZ (suc n) f) (+-identityʳ (f i))
  (+-mono-≤ (sumZ-term≤ n f (λ j j<n → h j (m<n⇒m<1+n j<n)) i i<n) (h n (n<1+n n)))
... | inj₂ refl = subst (_≤ sumZ (suc n) f) (+-identityˡ (f n))
  (+-monoˡ-≤ (f n) (sumZ-nonneg n f (λ j j<n → h j (m<n⇒m<1+n j<n))))

sumZ-zero⇒ : ∀ n (f : ℕ → ℤ) → (∀ i → i <ₙ n → 0ℤ ≤ f i) → sumZ n f ≡ 0ℤ → ∀ i → i <ₙ n → f i ≡ 0ℤ
sumZ-zero⇒ n f h e i i<n = ≤-antisym (subst (f i ≤_) e (sumZ-term≤ n f h i i<n)) (h i i<n)

-- The embedding ℕ → ℤ commutes with sums.
sumZ-pos : ∀ n (f : ℕ → ℕ) → sumZ n (λ j → + f j) ≡ + sumN n f
sumZ-pos n f = sym (hom ℕ+ ℤ+ sumN-rules sumZ-rules (record { isMagmaHomomorphism = record
  { isRelHomomorphism = record { cong = cong (λ (m : ℕ) → + m) } ; homo = pos-+ } ; ε-homo = refl }) n f)
