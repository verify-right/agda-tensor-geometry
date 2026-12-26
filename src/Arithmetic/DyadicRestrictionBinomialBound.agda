{-# OPTIONS --safe --without-K #-}
-- Copy count for the ⊕-compatibility of ⪯M.
--
-- (Y ⊕ Y′)ⁿ contains C(n,j) direct copies of the block Yʲ ⊗ Y′ⁿ⁻ʲ, and (X ⊕ X′)ⁿ contains C(n,j) copies of
-- Xʲ ⊗ X′ⁿ⁻ʲ. If m_j and m′_{n-j} copies of the Y-block approximate the X-block, one copy of (Y ⊕ Y′)ⁿ supplies
-- C(n,j) Y-blocks, so M copies of (Y ⊕ Y′)ⁿ supply M·C(n,j) of them, and the C(n,j) X-blocks need
-- C(n,j)·m_j·m′_{n-j}. Hence it suffices that M ≥ m_j·m′_{n-j} for every j ≤ n: the binomial factor cancels
-- and no entropy estimate is needed. The copy count is the maximum over j, and with the block levels j and n-j
-- (copies-bound) the Approx condition M^(k+1) ≤ 2ⁿ holds at the full level n.
module Arithmetic.DyadicRestrictionBinomialBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _⊔_; _∸_; _^_) renaming (_*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Arithmetic.DyadicRestrictionCopies using (copies-bound)

-- max f(0) … f(n)
maxUpTo : (ℕ → ℕ) → ℕ → ℕ
maxUpTo f zero    = f zero
maxUpTo f (suc n) = f (suc n) ⊔ maxUpTo f n

mutual
  le-maxUpTo : ∀ f n j → j ≤ n → f j ≤ maxUpTo f n
  le-maxUpTo f zero    zero    _  = NP.≤-refl
  le-maxUpTo f (suc n) j       j≤ = le-step f n j (NP.m≤n⇒m<n∨m≡n j≤)

  le-step : ∀ f n j → j ℕ.< suc n ⊎ j ≡ suc n → f j ≤ f (suc n) ⊔ maxUpTo f n
  le-step f n j (inj₁ j<) = NP.≤-trans (le-maxUpTo f n j (NP.<⇒≤pred j<)) (NP.m≤n⊔m (f (suc n)) (maxUpTo f n))
  le-step f n j (inj₂ refl) = NP.m≤m⊔n (f (suc n)) (maxUpTo f n)

-- A bound shared by all f j is a bound on the maximum, for any monotone-free predicate "≤ B after applying g".
-- The maximum is one of its arguments, so it inherits any bound that each f j satisfies.
maxUpTo-sel : ∀ f n → Σ ℕ (λ j → j ≤ n × maxUpTo f n ≡ f j)
maxUpTo-sel f zero    = zero , NP.≤-refl , refl
maxUpTo-sel f (suc n) with NP.⊔-sel (f (suc n)) (maxUpTo f n)
... | inj₁ eq = suc n , NP.≤-refl , eq
... | inj₂ eq with maxUpTo-sel f n
...   | j , j≤ , e = j , NP.m≤n⇒m≤1+n j≤ , trans eq e

-- If every f j (j ≤ n) has f j ^ r ≤ B, so does the maximum.
maxUpTo-bound : ∀ f n r B → (∀ j → j ≤ n → f j ^ r ≤ B) → maxUpTo f n ^ r ≤ B
maxUpTo-bound f n r B h with maxUpTo-sel f n
... | j , j≤ , e = subst (λ x → x ^ r ≤ B) (sym e) (h j j≤)

-- Copy count of (Y ⊕ Y′)ⁿ: m_j copies at level j and m′_{n-j} at level n-j (j ≤ n) give a common count M,
-- M ≥ m_j·m′_{n-j} for all j ≤ n, with M^(k+1) ≤ 2ⁿ.
block-copies : ∀ k n (m m′ : ℕ → ℕ) →
  (∀ j → j ≤ n → m j ^ suc k ≤ 2 ^ j) → (∀ j → j ≤ n → m′ (n ∸ j) ^ suc k ≤ 2 ^ (n ∸ j)) →
  Σ ℕ λ M → M ^ suc k ≤ 2 ^ n × (∀ j → j ≤ n → m j ×ₙ m′ (n ∸ j) ≤ M)
block-copies k n m m′ a b = maxUpTo f n , maxUpTo-bound f n (suc k) (2 ^ n) h , λ j j≤ → le-maxUpTo f n j j≤
  where
  f : ℕ → ℕ
  f j = m j ×ₙ m′ (n ∸ j)
  h : ∀ j → j ≤ n → f j ^ suc k ≤ 2 ^ n
  h j j≤ = subst (λ e → f j ^ suc k ≤ 2 ^ e) (NP.m+[n∸m]≡n j≤) (copies-bound k (m j) (m′ (n ∸ j)) j (n ∸ j) (a j j≤) (b j j≤))
