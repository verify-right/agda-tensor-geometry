{-# OPTIONS --safe --without-K #-}
-- Smith prefix products are log-concave.
--
-- Let g_k = d_1 ⋯ d_k be the product of the first k invariant factors of a Smith derivation
-- (`Integer.SmithPrefix.prefix`), with d_i ∣ d_{i+1} and d_i = 0 beyond the rank. Then
--     g_{k+1}² ∣ g_k · g_{k+2}.                                           (`prefix-concave`)
-- Proof. g_{k+1} = g_k d_{k+1} and g_{k+2} = g_{k+1} d_{k+2}. If d_{k+2} = c d_{k+1}, then
-- g_k g_{k+2} = c · g_{k+1}². The chain d_i ∣ d_{i+1} (`factor-chain`) is read off the pivot step: the
-- pivot divides every entry of the remaining block, in particular its own pivot.
-- Use: p-adic valuations of g_k are the minimal valuations of k-minors, so log-concavity makes the
-- local profile of a weighted-minor maximum nonincreasing (`Arithmetic.MinorScoreConcave`).
module Arithmetic.SmithPrefixConcave where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base using (+_)
import Data.Integer.Divisibility.Signed as ZD
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot)
open import Integer.SmithPrefix using (factor; product; prefix)

private
  n∣0 : ∀ n → n ∣ 0
  n∣0 n = divides 0 refl

-- The next factor is a multiple of the pivot.
pivot-divides : ∀ {m n} {A : Matrix m n} (s : Smith A) d → (∀ i j → + suc d ZD.∣ A i j) → suc d ∣ factor s 0
pivot-divides (no-rows _) d dv = n∣0 _
pivot-divides (no-cols _) d dv = n∣0 _
pivot-divides (zeros _ _) d dv = n∣0 _
pivot-divides (pivot d′ B e dv′ s) d dv = ZD.∣⇒∣ᵤ (subst (+ suc d ZD.∣_) (e zero zero) (dv zero zero))
  where open import Data.Fin.Base using (zero)

-- Consecutive invariant factors divide each other.
factor-chain : ∀ {m n} {A : Matrix m n} (s : Smith A) i → factor s i ∣ factor s (suc i)
factor-chain (no-rows _) i = n∣0 _
factor-chain (no-cols _) i = n∣0 _
factor-chain (zeros _ _) i = n∣0 _
factor-chain (pivot d B e dv s) zero = pivot-divides s d dv
factor-chain (pivot d B e dv s) (suc i) = factor-chain s i

product-snoc : ∀ g k → product g (suc k) ≡ product g k * g k
product-snoc g zero = trans (NP.*-identityʳ (g 0)) (sym (NP.*-identityˡ (g 0)))
product-snoc g (suc k) = trans (cong (g 0 *_) (product-snoc (λ i → g (suc i)) k))
  (assoc (g 0) (product (λ i → g (suc i)) k) (g (suc k)))
  where assoc : ∀ a b c → a * (b * c) ≡ a * b * c
        assoc = solve-∀

prefix-concave : ∀ {m n} {A : Matrix m n} (s : Smith A) k →
  prefix s (suc k) * prefix s (suc k) ∣ prefix s k * prefix s (suc (suc k))
prefix-concave s k = alg (factor-chain s k)
  where
  P = prefix s k
  a = factor s k
  b = factor s (suc k)
  e1 : prefix s (suc k) ≡ P * a
  e1 = product-snoc (factor s) k
  e2 : prefix s (suc (suc k)) ≡ P * a * b
  e2 = trans (product-snoc (factor s) (suc k)) (cong (_* b) e1)
  alg : a ∣ b → prefix s (suc k) * prefix s (suc k) ∣ P * prefix s (suc (suc k))
  alg (divides c eq) = divides c (trans (cong (P *_) e2) (trans (cong (λ z → P * (P * a * z)) eq)
    (trans (r P a c) (cong (λ z → c * (z * z)) (sym e1)))))
    where r : ∀ P a c → P * (P * a * (c * a)) ≡ c * ((P * a) * (P * a))
          r = solve-∀
