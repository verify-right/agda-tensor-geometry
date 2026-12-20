{-# OPTIONS --safe --without-K #-}
-- Executable instances of `Arithmetic.SquareLocalDegree`, including the n = 0 edge case.
module Arithmetic.SquareLocalDegreeExample where

open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _≤_; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Arithmetic.SquareLocalDegree
  using (local-degree-bound; local-degree-clear; local-epsilon-bound; local-epsilon-pair-bound)

-- n = 0: the only choice is h = v = 0, and the bound 0 ≤ 0 holds.
degree-bound-n0 : 0 * 0 + 2 * 0 * 0 ≤ 3 * 0 * 0
degree-bound-n0 = local-degree-bound 0 0 0 z≤n z≤n

degree-clear-n0 : (3 * 0 * 0 ∸ (0 * 0 + 2 * 0 * 0)) + (0 * 0 + 2 * 0 * 0) ≡ 3 * 0 * 0
degree-clear-n0 = local-degree-clear 0 0 0 z≤n z≤n

-- A nontrivial instance: n = 2, h = 1, v₁ = 2, v₂ = 0, g = 2. The raw exponent is
-- 2·1·2 + (3·2·2 ∸ (1·1 + 2·1·0)) + 2·2 = 4 + 11 + 4 = 19 ≤ 24 = 6·2².
epsilon-bound-instance :
  2 * 1 * 2 + (3 * 2 * 2 ∸ (1 * 1 + 2 * 1 * 0)) + 2 * 2 ≤ 6 * 2 * 2
epsilon-bound-instance =
  local-epsilon-bound 2 1 2 0 2 (s≤s z≤n) (s≤s (s≤s z≤n)) z≤n (s≤s (s≤s z≤n))

-- Pairing the same instance on both diagonals stays below 12·2² = 48.
epsilon-pair-bound-instance :
  (2 * 1 * 2 + (3 * 2 * 2 ∸ (1 * 1 + 2 * 1 * 0)) + 2 * 2)
    + (2 * 1 * 2 + (3 * 2 * 2 ∸ (1 * 1 + 2 * 1 * 0)) + 2 * 2)
  ≤ 12 * 2 * 2
epsilon-pair-bound-instance =
  local-epsilon-pair-bound 2 1 2 0 2 1 2 0 2
    (s≤s z≤n) (s≤s (s≤s z≤n)) z≤n (s≤s (s≤s z≤n)) (s≤s z≤n) (s≤s (s≤s z≤n)) z≤n (s≤s (s≤s z≤n))
