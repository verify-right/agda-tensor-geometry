{-# OPTIONS --safe --without-K #-}
-- Bernoulli's inequality without division: w^n (w+n) ≤ w (w+1)^n.
--
-- For w ≥ 1, dividing by w^(n+1) gives the usual 1 + n/w ≤ (1 + 1/w)^n. The induction step
-- multiplies the hypothesis by w + 1 and drops the term n·w^n.
module Arithmetic.BernoulliInequality where

open import Algebra.Properties.CommutativeSemigroup using (x∙yz≈y∙xz)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym)

bernoulli : ∀ w n → w ^ n * (w + n) ≤ w * suc w ^ n
bernoulli w zero = ≤-reflexive (trans (*-identityˡ (w + 0)) (trans (+-identityʳ w) (sym (*-identityʳ w))))
bernoulli w (suc n) = begin
  w * x * (w + suc n)            ≤⟨ m≤m+n _ (x * n) ⟩
  w * x * (w + suc n) + x * n    ≡⟨ expand x w n ⟩
  suc w * (x * (w + n))          ≤⟨ *-monoʳ-≤ (suc w) (bernoulli w n) ⟩
  suc w * (w * suc w ^ n)        ≡⟨ x∙yz≈y∙xz *-commutativeSemigroup (suc w) w (suc w ^ n) ⟩
  w * (suc w * suc w ^ n)        ∎
  where
  open ≤-Reasoning
  x = w ^ n
  expand : ∀ x w n → w * x * (w + suc n) + x * n ≡ suc w * (x * (w + n))
  expand = solve-∀
