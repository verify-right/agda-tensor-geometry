{-# OPTIONS --safe --without-K #-}
-- Arithmetic core of Corollary 3.3 (Chen–Yuan, arXiv:2611.28474v2, as reported): the "cleared form" of
-- "some factor is at least the m-th root".
--
-- Theorem 3.2 gives ∏_{j ≠ i} Q_{i,j} ≥ R_i, a product of k−1 factors. If a product of m = k−1 ≥ 1 naturals
-- is at least R, the largest factor q satisfies qᵐ ≥ R, because every factor is ≤ q. No field, tensor or
-- size hypothesis is used here: this step is plain ℕ arithmetic.
module Arithmetic.MaxFactorBound where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _≤_)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (∃; _,_)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Arithmetic.FinProductPower using (∏; ∏-mono)

-- A factor that dominates all the others.
argmax : ∀ {n} (q : Fin (suc n) → ℕ) → ∃ λ j → ∀ i → q i ≤ q j
argmax {zero} q = zero , λ { zero → ≤-refl }
argmax {suc n} q with argmax (q ∘ suc)
... | j , h with q zero ≤? q (suc j)
...   | yes le = suc j , λ { zero → le ; (suc i) → h i }
...   | no ¬le = zero , λ { zero → ≤-refl ; (suc i) → ≤-trans (h i) (≰⇒≥ ¬le) }

-- A constant product is a power.
∏-const : ∀ n (a : ℕ) → ∏ {n} (λ _ → a) ≡ a ^ n
∏-const zero    a = refl
∏-const (suc n) a = cong (a *_) (∏-const n a)

-- Cleared form of Corollary 3.3: R ≤ ∏ q gives some j with R ≤ (q j)^m, for m factors.
max-factor : ∀ {m} (q : Fin (suc m) → ℕ) {R} → R ≤ ∏ q → ∃ λ j → R ≤ q j ^ suc m
max-factor {m} q {R} h with argmax q
... | j , dom = j , ≤-trans h (≤-trans (∏-mono dom) (≤-reflexive (∏-const (suc m) (q j))))
