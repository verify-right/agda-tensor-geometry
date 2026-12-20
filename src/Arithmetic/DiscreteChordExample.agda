{-# OPTIONS --safe --without-K #-}
module Arithmetic.DiscreteChordExample where

open import Data.Nat.Base using (_+_; ℕ; zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Arithmetic.LinearOverheadExample using (counts)
open import Arithmetic.DiscreteChord N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤ (λ a b d → N.+-cancelʳ-≤ d a b)
open import Arithmetic.CornerRoute N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤ (λ a b d → N.+-cancelʳ-≤ d a b)
open import Arithmetic.CornerIteration N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤

-- Values of the square at 0,1,2,3. Nothing outside this interval
-- enters the comparison at one third of the chord.
private
  f : ℕ → ℕ
  f 0 = 0
  f 1 = 1
  f 2 = 4
  f 3 = 9
  f _ = 0

  grid : Grid.Midpoints f 3
  grid zero _ = N.m≤m+n 2 2
  grid (suc zero) _ = N.m≤m+n 8 2
  grid (suc (suc i)) (s≤s (s≤s (s≤s ())))

one-third : 3 ≤ 9
one-third = Grid.chord f 1 2 grid

-- A route with nonzero baseline and correction. The induced U 3
-- estimate has a single correction term even after doubling.
corrected : 20 ≤ 32
corrected = route 1 2 3 2 4 2 10 16 16 (N.m≤m+n 20 12) N.≤-refl N.≤-refl

-- The two inequalities for denominators 4 and 2 give denominator 3.
intermediate : U 2 2 3 1
intermediate = advance half 1 2 3 1 (N.m≤m+n 8 2) N.≤-refl
  where
  half : ∀ a b → a + a ≤ b + b → a ≤ b
  half a b h = N.≮⇒≥ λ lt → N.<⇒≱ (N.+-mono-< lt lt) h

constant-ray : 5 ≤ 5
constant-ray = Grid.bounded-ray (λ _ → 5) counts z≤n 5
  (λ _ → N.≤-refl) (λ _ _ _ → N.≤-refl)
