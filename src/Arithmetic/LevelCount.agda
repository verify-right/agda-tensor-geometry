{-# OPTIONS --safe --without-K #-}
-- Counting low-level exponent tuples (the count in Camps Moreno et al., DCC 94:81, Lemma 5.3).
-- count m d is the number of i ∈ ℕ^m with |i| = i₁ + ⋯ + i_m ≤ d (for d = r − 1 these lie in [0, r−1]^m automatically).
-- Its recursion is the split on the first coordinate: either i₁ = 0 (an (m−1)-tuple of level ≤ d) or i₁ ≥ 1
-- (subtract 1 from i₁: an m-tuple of level ≤ d − 1). `count-binomial`: count m d = C(m + d, m) (Pascal's rule).
-- The graded-lex prefix part of Lemma 5.3 is not formalized.
module Arithmetic.LevelCount where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; z≤n)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Nat.Combinatorics using (_C_; nCk≡nC[n∸k]; nCn≡1; nCk+nC[k+1]≡[n+1]C[k+1])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

count : ℕ → ℕ → ℕ
count zero d = 1
count (suc m) zero = 1
count (suc m) (suc d) = count m (suc d) + count (suc m) d

count-binomial : ∀ m d → count m d ≡ (m + d) C m
count-binomial zero d = sym (trans (nCk≡nC[n∸k] {0} {d} z≤n) (nCn≡1 d))
count-binomial (suc m) zero = sym (trans (cong (_C suc m) (+-identityʳ (suc m))) (nCn≡1 (suc m)))
count-binomial (suc m) (suc d) =
  trans (cong₂ _+_ (count-binomial m (suc d)) (trans (count-binomial (suc m) d) (cong (_C suc m) (sym (+-suc m d)))))
  (trans (nCk+nC[k+1]≡[n+1]C[k+1] (m + suc d) m) refl)
