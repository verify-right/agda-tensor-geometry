{-# OPTIONS --safe --without-K #-}
-- Block-length arithmetic for the polynomial block comparison.
-- The n-th power of a polynomial with s terms has at most (n+1)^s monomials
-- (Arithmetic.ExponentSupportCount.length-exps).  If L ≤ (n+1)^s and R ≤ (n+1)^t count the
-- monomials of the blocks P^n and Q^n, the loss L·R is absorbed by any tolerance
-- (k+2)/(k+1) at a suitable block length n:  L·R·(k+1)^n ≤ (k+2)^n
-- (Arithmetic.PolynomialFactor.absorb with d = s+t, h = 1).
-- Iterating m blocks multiplies the loss to (L·R)^m, still below the m-th power of the tolerance.
module Arithmetic.BlockTolerance where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Product.Base using (∃; _×_; _,_)
open import Arithmetic.PolynomialFactor using (absorb)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open ≤-Reasoning

-- Some block length n ≥ 1 absorbs the monomial counts of both blocks.
block-tolerance : ∀ s t k → ∃ λ n → 1 ≤ n × ∀ {L R} →
  L ≤ suc n ^ s → R ≤ suc n ^ t → L * R * suc k ^ n ≤ suc (suc k) ^ n
block-tolerance s t k with absorb (s + t) 1 k
... | n , pos , h = n , pos , λ {L} {R} hL hR → begin
  L * R * suc k ^ n
    ≤⟨ *-monoˡ-≤ (suc k ^ n) (*-mono-≤ hL hR) ⟩
  (suc n ^ s * suc n ^ t) * suc k ^ n
    ≡⟨ cong (_* suc k ^ n) (sym (^-distribˡ-+-* (suc n) s t)) ⟩
  suc n ^ (s + t) * suc k ^ n
    ≡⟨ cong (λ z → z ^ (s + t) * suc k ^ n) (cong suc (sym (*-identityʳ n))) ⟩
  suc (n * 1) ^ (s + t) * suc k ^ n
    ≤⟨ h ⟩
  suc (suc k) ^ n ∎

-- m blocks, with N = L·R: N^m (k+1)^(n m) ≤ (k+2)^(n m).
iterate : ∀ {N k n} → N * suc k ^ n ≤ suc (suc k) ^ n → ∀ m →
  N ^ m * suc k ^ (n * m) ≤ suc (suc k) ^ (n * m)
iterate {N} {k} {n} h zero = ≤-reflexive (cong₂′ (n * 0) (*-zeroʳ n))
  where
  cong₂′ : ∀ z → z ≡ 0 → 1 * suc k ^ z ≡ suc (suc k) ^ z
  cong₂′ z refl = refl
iterate {N} {k} {n} h (suc m) = begin
  N ^ suc m * suc k ^ (n * suc m)
    ≡⟨ cong (N ^ suc m *_) (cong (suc k ^_) (*-suc n m)) ⟩
  N ^ suc m * suc k ^ (n + n * m)
    ≡⟨ cong (N ^ suc m *_) (^-distribˡ-+-* (suc k) n (n * m)) ⟩
  (N * N ^ m) * (suc k ^ n * suc k ^ (n * m))
    ≡⟨ shuffle N (N ^ m) (suc k ^ n) (suc k ^ (n * m)) ⟩
  (N * suc k ^ n) * (N ^ m * suc k ^ (n * m))
    ≤⟨ *-mono-≤ h (iterate {N} {k} {n} h m) ⟩
  suc (suc k) ^ n * suc (suc k) ^ (n * m)
    ≡⟨ sym (^-distribˡ-+-* (suc (suc k)) n (n * m)) ⟩
  suc (suc k) ^ (n + n * m)
    ≡⟨ cong (suc (suc k) ^_) (sym (*-suc n m)) ⟩
  suc (suc k) ^ (n * suc m) ∎
  where
  shuffle : ∀ a b c d → a * b * (c * d) ≡ a * c * (b * d)
  shuffle = solve-∀
