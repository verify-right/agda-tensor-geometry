{-# OPTIONS --safe --without-K #-}
-- n successive increments of a fixed rational.
--
-- Fix a rational c. A chain of length n from b to g starts at b and ends
-- at g, and each step replaces the current value b by an intermediate m
-- with m ≤ b + c. The empty chain has length zero, so g is b.
--
-- Every such chain satisfies
--
--   g ≤ b + natℚ n * c.
--
-- At length zero the right-hand side is b, because natℚ 0 is 0ℚ. At a
-- successor, the inductive hypothesis and m ≤ b + c give
-- g ≤ (b + c) + natℚ n * c. Associativity moves the parenthesis to
-- c + natℚ n * c, and Arithmetic.NatRational.scale-suc rewrites that sum
-- as natℚ (suc n) * c. Addition of rationals is monotone in each argument
-- (Data.Rational.Properties.+-mono-≤), with no hypothesis on the sign of c.

module Arithmetic.BoundChain where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_)
open import Data.Rational.Properties
  using (+-assoc; +-identityʳ; *-zeroˡ; +-mono-≤; ≤-refl; ≤-reflexive; ≤-trans)
open import Arithmetic.NatRational using (natℚ; nat-zero; scale-suc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; cong; module ≡-Reasoning)

open ≡-Reasoning

-- A chain of n increments of c from b to g.
data Chain (c : ℚ) : ℚ → ℚ → ℕ → Set where
  stop : ∀ {b} → Chain c b b zero
  step : ∀ {b m g n} → m ≤ b + c → Chain c m g n → Chain c b g (suc n)

-- n increments of c from b reach at most b + natℚ n * c.
chain-le : ∀ {c b g n} → Chain c b g n → g ≤ b + natℚ n * c
chain-le {c} {b} stop = ≤-reflexive (sym rhs)
  where
  rhs : b + natℚ 0 * c ≡ b
  rhs = begin
    b + natℚ 0 * c ≡⟨ cong (b +_) (cong (_* c) nat-zero) ⟩
    b + 0ℚ * c     ≡⟨ cong (b +_) (*-zeroˡ c) ⟩
    b + 0ℚ         ≡⟨ +-identityʳ b ⟩
    b              ∎
chain-le {c} {b} (step {m = m} {n = n} m≤b+c tail) =
  ≤-trans (≤-trans (chain-le tail) (+-mono-≤ m≤b+c ≤-refl))
          (≤-reflexive rhs)
  where
  rhs : (b + c) + natℚ n * c ≡ b + natℚ (suc n) * c
  rhs = begin
    (b + c) + natℚ n * c ≡⟨ +-assoc b c (natℚ n * c) ⟩
    b + (c + natℚ n * c) ≡⟨ cong (b +_) (scale-suc n c) ⟩
    b + natℚ (suc n) * c ∎
