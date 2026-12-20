{-# OPTIONS --safe --without-K #-}
-- A finite denominator bound for Eto, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- At tolerance 1/k, absorb a polynomial factor in (1+1/k)^n.
module Arithmetic.PolynomialFactor where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_; _^_; _≤_)
import Data.Nat.Properties as N
open import Algebra.Properties.CommutativeSemigroup N.*-commutativeSemigroup using (x∙yz≈y∙xz)
open import Arithmetic.TriangleSupport using () renaming (double to twice)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Tensor.Overhead using (good-power)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; trans)

private
  rearrange : ∀ k j x → suc (k + j) * (k * x) + j * x ≡ suc k * ((k + j) * x)
  rearrange = solve-∀

  bernoulli : ∀ k j → (k + j) * k ^ j ≤ k * suc k ^ j
  bernoulli k zero rewrite N.+-identityʳ k = N.≤-refl
  bernoulli k (suc j) rewrite N.+-suc k j =
    N.≤-trans (N.m≤m+n (suc (k + j) * (k * k ^ j)) (j * k ^ j))
    (N.≤-trans (N.≤-reflexive (rearrange k j (k ^ j)))
    (N.≤-trans (N.*-monoʳ-≤ (suc k) (bernoulli k j))
      (N.≤-reflexive (x∙yz≈y∙xz (suc k) k (suc k ^ j)))))

  double : ∀ k → 2 * suc k ^ suc k ≤ suc (suc k) ^ suc k
  double k = N.*-cancelˡ-≤ (suc k)
    (N.≤-trans (N.≤-reflexive (trans (sym (N.*-assoc (suc k) 2 (suc k ^ suc k)))
      (cong (_* (suc k ^ suc k)) (trans (N.*-comm (suc k) 2) (twice (suc k))))))
      (bernoulli (suc k) (suc k)))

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
