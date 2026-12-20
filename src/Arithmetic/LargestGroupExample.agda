{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.LargestGroup` instantiated over ℕ with its usual order, x = 2, y = 3, n = 2.
module Arithmetic.LargestGroupExample where

open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
  using (+-*-commutativeSemiring; ≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; ≤-total)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Properties.CommutativeSemiring.Binomial +-*-commutativeSemiring using (binomialTerm)
open import Arithmetic.LargestGroup +-*-commutativeSemiring _≤_ ≤-refl ≤-trans ≤-reflexive +-mono-≤
  using (binomial-bound; module MaxIndex)

-- The three terms of (2+3)^2 = 25: 9, 12, 4 (k = 0, 1, 2); the largest is 12.
term-0 : binomialTerm 2 3 2 zero ≡ 9
term-0 = refl

term-1 : binomialTerm 2 3 2 (suc zero) ≡ 12
term-1 = refl

term-2 : binomialTerm 2 3 2 (suc (suc zero)) ≡ 4
term-2 = refl

-- Taking U = 12 (an upper bound on every term) bounds (2+3)^2 = 25 by 3 * 12 = 36.
bound-by-12 : 25 ≤ 36
bound-by-12 = binomial-bound 2 2 3 12 λ
  { zero → s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
  ; (suc zero) → ≤-refl
  ; (suc (suc zero)) → s≤s (s≤s (s≤s (s≤s z≤n))) }

-- The maximizing-index version finds i⋆ = suc zero (the term 12) on its own, from totality
-- of ≤ alone, with no upper bound supplied, and bounds (2+3)^2 by 3 * binomialTerm 2 3 2 i⋆.
open MaxIndex ≤-total using (binomial-bound-max)

i⋆-is-the-k=1-term : proj₁ (binomial-bound-max 2 2 3) ≡ suc zero
i⋆-is-the-k=1-term = refl
