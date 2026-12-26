{-# OPTIONS --safe --without-K #-}
-- A finite denominator bound for Eto, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- At tolerance 1/k, absorb a polynomial factor in (1+1/k)^n.
module Arithmetic.PolynomialFactor where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_; _^_; _≤_)
import Data.Nat.Properties as N
open import Arithmetic.BernoulliInequality using (bernoulli)
open import Arithmetic.TriangleSupport using () renaming (double to twice)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Tensor.Overhead using (good-power)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; trans)

private
  double : ∀ k → 2 * suc k ^ suc k ≤ suc (suc k) ^ suc k
  double k = N.*-cancelˡ-≤ (suc k)
    (N.≤-trans (N.≤-reflexive (trans (sym (N.*-assoc (suc k) 2 (suc k ^ suc k)))
      (cong (_* (suc k ^ suc k)) (trans (N.*-comm (suc k) 2) (twice (suc k))))))
      (N.≤-trans (N.≤-reflexive (N.*-comm (suc k + suc k) (suc k ^ suc k))) (bernoulli (suc k) (suc k))))

  blocks : ∀ k b → 2 ^ b * suc k ^ (suc k * b) ≤ suc (suc k) ^ (suc k * b)
  blocks k b rewrite sym (N.^-*-assoc (suc k) (suc k) b)
    | sym (N.^-*-assoc (suc (suc k)) (suc k) b)
    | sym (N.^-distribʳ-* b 2 (suc k ^ suc k)) = N.^-monoˡ-≤ b (double k)

  pad : ∀ k a j c → c * suc k ^ a ≤ suc (suc k) ^ a →
    c * suc k ^ (a + j) ≤ suc (suc k) ^ (a + j)
  pad k a j c h rewrite N.^-distribˡ-+-* (suc k) a j
    | N.^-distribˡ-+-* (suc (suc k)) a j
    | sym (N.*-assoc c (suc k ^ a) (suc k ^ j)) =
      N.*-mono-≤ h (N.^-monoˡ-≤ j (N.n≤1+n (suc k)))

absorb : ∀ d h k → ∃ λ n → 1 ≤ n ×
  (suc (n * h) ^ d * suc k ^ n ≤ suc (suc k) ^ n)
absorb d h k with good-power d h (suc k)
... | n , b , pos , rate , cost = n , pos , N.≤-trans (N.*-monoˡ-≤ (suc k ^ n) cost)
  (extend n rate)
  where
  extend : ∀ t → suc k * b ≤ t → 2 ^ b * suc k ^ t ≤ suc (suc k) ^ t
  extend t le with N.m≤n⇒∃[o]m+o≡n le
  ... | j , Relation.Binary.PropositionalEquality.refl = pad k (suc k * b) j (2 ^ b) (blocks k b)
