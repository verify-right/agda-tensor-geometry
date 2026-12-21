{-# OPTIONS --safe --without-K #-}
-- Reciprocals of a rational square weight.
--
-- A value e i ∈ ℚ \ {0} has reciprocal 1 / e i, and e i · (1 / e i) = 1.
-- These reciprocals are the inverse of a SquareWeights.Weight. On a paired
-- index, SquarePowerWeights.power-entry identifies the fourth-power entry
-- with the product of the two squares. The product of the four reciprocals
-- is the inverse of that product, so it inverts the powered entry.
--
-- The zeroth power is the unit weight on a one-point index. Its entry and
-- its inverse are both 1.
--
-- Eto, Theorem 7.8, the passage from one weighted square to its powers.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
module Arithmetic.SquareWeightUnits where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; 1/_; ≢-nonZero)
open import Data.Rational.Properties using (+-*-commutativeRing; *-inverseʳ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong)
open CommutativeRing +-*-commutativeRing using (_*_; *-cong; refl; sym; trans)
open import Arithmetic.SquareWeights +-*-commutativeRing
  using (Weight; entry; inverse; *-inverse)
open import Arithmetic.SquarePowerWeights +-*-commutativeRing
  using (powerWeight; power-entry; paired; forward; twoSquares; four-inverse)

-- Pointwise reciprocals of nonzero rational values.
weight : ∀ {q} (e : Fin q → ℚ) → (∀ i → e i ≢ 0ℚ) → Weight (Fin q)
weight e nz = record
  { entry     = e
  ; inverse   = λ i → (1/ e i) {{≢-nonZero (nz i)}}
  ; *-inverse = λ i → *-inverseʳ (e i) {{≢-nonZero (nz i)}}
  }

-- The four reciprocals, associated as the inverse of two squares.
witness : ∀ {q} (e : Fin q → ℚ) (nz : ∀ i → e i ≢ 0ℚ) →
  Fin q → Fin q → Fin q → Fin q → ℚ
witness e nz a b c d =
  let w = weight e nz in
  (inverse w a * inverse w b) * (inverse w c * inverse w d)

-- power-entry carries the reciprocal equation to the fourth power.
preserved : ∀ {q} (e : Fin q → ℚ) (nz : ∀ i → e i ≢ 0ℚ) →
  (a b c d : Fin q) →
  entry (powerWeight (weight e nz) 4) (forward {q} (paired {q} a b c d))
    * witness e nz a b c d
  ≡ 1ℚ
preserved {q} e nz a b c d =
  trans step₁ (trans step₂ step₃)
  where
  w = weight e nz
  p = paired {q} a b c d
  step₁ : entry (powerWeight w 4) (forward {q} p) * witness e nz a b c d
        ≡ entry (twoSquares w) p * witness e nz a b c d
  step₁ = *-cong (power-entry w a b c d) refl
  step₂ : entry (twoSquares w) p * witness e nz a b c d
        ≡ entry (twoSquares w) p * inverse (twoSquares w) p
  step₂ = cong (entry (twoSquares w) p *_) (sym (four-inverse w a b c d))
  step₃ : entry (twoSquares w) p * inverse (twoSquares w) p ≡ 1ℚ
  step₃ = *-inverse (twoSquares w) p

-- The zeroth power is the unit weight.
at-zero : ∀ {q} (e : Fin q → ℚ) (nz : ∀ i → e i ≢ 0ℚ) (i : Fin 1) →
  entry (powerWeight (weight e nz) 0) i
    * inverse (powerWeight (weight e nz) 0) i
  ≡ 1ℚ
at-zero e nz i = *-inverse (powerWeight (weight e nz) 0) i
