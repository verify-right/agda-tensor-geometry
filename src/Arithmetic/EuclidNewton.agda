{-# OPTIONS --safe --without-K #-}
-- Rational enclosure of a Euclidean length by one Newton step.
--
-- A length ℓ of a rational vector is not rational. Every inequality that
-- the far-point estimate of Eto, The Integers We Thought We Knew, Lemma
-- A.6(d) needs about it follows from the defining equation ℓ² = m² + s,
-- so ℓ enters only as a witness:
--   2m(ℓ − m) ≤ s,   i.e.  ℓ ≤ m + s/(2m)  for m > 0,
-- because s − 2m(ℓ − m) = (ℓ − m)² ≥ 0.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Far-point excess. For a point set S in the box [−ρ,ρ]² and t > ρ, the
-- convex hull of S ∪ {(±t,0)} lies in the hexagon with vertices (±t,0),
-- (±ρ,±ρ). Its half perimeter is 2ℓ + 2ρ with ℓ² = (t−ρ)² + ρ². Taking
-- m = t − ρ and s = ρ², the half perimeter exceeds 2t by at most ρ²/(t−ρ):
--   (2ℓ + 2ρ − 2t)·(t − ρ) ≤ ρ².
-- Containment of hulls and monotonicity of the half perimeter under it are
-- not proved here; the module proves the algebraic step only.
module Arithmetic.EuclidNewton where

open import Data.Rational.Base using (ℚ; 0ℚ; NonNegative; nonNegative; _+_; _-_; _*_; _≤_; -_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans; sym)

-- A square is nonnegative.
square-nonneg : ∀ p → 0ℚ ≤ p * p
square-nonneg p with Q.≤-total 0ℚ p
... | inj₁ 0≤p = Q.nonNegative⁻¹ (p * p)
  where
  instance
    _ : NonNegative p
    _ = nonNegative 0≤p
    _ : NonNegative (p * p)
    _ = Q.nonNeg*nonNeg⇒nonNeg p p
... | inj₂ p≤0 = Q.≤-trans (Q.nonNegative⁻¹ (- p * - p)) (Q.≤-reflexive eq)
  where
  instance
    _ : NonNegative (- p)
    _ = nonNegative (Q.neg-antimono-≤ p≤0)
    _ : NonNegative (- p * - p)
    _ = Q.nonNeg*nonNeg⇒nonNeg (- p) (- p)
  neg² : ∀ p → - p * - p ≡ p * p
  neg² = solve-∀
  eq : - p * - p ≡ p * p
  eq = neg² p

-- Newton step: ℓ² = m² + s implies 2m(ℓ − m) ≤ s.
newton : ∀ m ℓ s → ℓ * ℓ ≡ m * m + s → (m + m) * (ℓ - m) ≤ s
newton m ℓ s eq =
  Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ x)))
    (Q.≤-trans (Q.+-monoʳ-≤ x (square-nonneg (ℓ - m)))
      (Q.≤-reflexive (sym split)))
  where
  x = (m + m) * (ℓ - m)
  ident : ∀ m ℓ → (m + m) * (ℓ - m) + (ℓ - m) * (ℓ - m) ≡ ℓ * ℓ - m * m
  ident = solve-∀
  cancel : ∀ m s → (m * m + s) - m * m ≡ s
  cancel = solve-∀
  split : s ≡ x + (ℓ - m) * (ℓ - m)
  split = trans (sym (cancel m s))
            (trans (cong (_- m * m) (sym eq)) (sym (ident m ℓ)))

-- Far-point excess of the hexagon: ℓ² = (t−ρ)² + ρ² implies
-- (2ℓ + 2ρ − 2t)(t − ρ) ≤ ρ².
far-point-excess : ∀ ρ t ℓ → ℓ * ℓ ≡ (t - ρ) * (t - ρ) + ρ * ρ →
  ((ℓ + ℓ) + (ρ + ρ) - (t + t)) * (t - ρ) ≤ ρ * ρ
far-point-excess ρ t ℓ eq =
  Q.≤-trans (Q.≤-reflexive (re ρ t ℓ)) (newton (t - ρ) ℓ (ρ * ρ) eq)
  where
  re : ∀ ρ t ℓ → ((ℓ + ℓ) + (ρ + ρ) - (t + t)) * (t - ρ)
                 ≡ ((t - ρ) + (t - ρ)) * (ℓ - (t - ρ))
  re = solve-∀
