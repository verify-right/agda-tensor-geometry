{-# OPTIONS --safe --without-K #-}
-- A star wire metric admits no saving for the crossing network.
--
-- A star metric on sites S is d(a,b) = w a + w b, with weights w a ≥ 0
-- (distance through a hub; it is a metric on distinct sites). For sites
-- X₊ X₋ Y₊ Y₋ C₁ C₂ and weights t u ρ ≥ 0 the saving is
--
--   t d(X₊,X₋) + u d(Y₊,Y₋) − t [d(X₊,C₁) + d(C₂,X₋)]
--                           − u [d(Y₊,C₁) + d(C₂,Y₋)] − ρ d(C₁,C₂).
--
-- Signatures (S a type, w : S → ℚ):
--   saving-formula : saving w … ≡ - ((t + u + ρ) * (w C₁ + w C₂))
--   no-saving      : 0 ≤ t → 0 ≤ u → 0 ≤ ρ → 0 ≤ w C₁ → 0 ≤ w C₂ →
--                    saving w … ≤ 0ℚ
--
-- Scope: star metrics only. Nothing is claimed for general tree metrics,
-- for sums of cut metrics, or for spectral realizability of any metric.
-- Quantum functionals give 2^(θ_a + θ_b) on wires, a star (reviewed
-- spectral-plane report, §3.1). Spectral existence and unconditional
-- sharpness of the crossing bound remain open.
module Arithmetic.StarNoSaving where

open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; -_; _≤_; NonNegative; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

module _ {S : Set} (w : S → ℚ) where

  d : S → S → ℚ
  d a b = w a + w b

  saving : (t u ρ : ℚ) (X₊ X₋ Y₊ Y₋ C₁ C₂ : S) → ℚ
  saving t u ρ X₊ X₋ Y₊ Y₋ C₁ C₂ =
    t * d X₊ X₋ + u * d Y₊ Y₋
    + (- (t * (d X₊ C₁ + d C₂ X₋))) + (- (u * (d Y₊ C₁ + d C₂ Y₋)))
    + (- (ρ * d C₁ C₂))

  saving-formula : ∀ t u ρ X₊ X₋ Y₊ Y₋ C₁ C₂ →
    saving t u ρ X₊ X₋ Y₊ Y₋ C₁ C₂ ≡ - ((t + u + ρ) * (w C₁ + w C₂))
  saving-formula t u ρ X₊ X₋ Y₊ Y₋ C₁ C₂ =
    eq t u ρ (w X₊) (w X₋) (w Y₊) (w Y₋) (w C₁) (w C₂)
    where
      eq : ∀ t u ρ a b c e f g →
        t * (a + b) + u * (c + e)
        + (- (t * ((a + f) + (g + b)))) + (- (u * ((c + f) + (g + e))))
        + (- (ρ * (f + g))) ≡ - ((t + u + ρ) * (f + g))
      eq = solve-∀

  no-saving : ∀ t u ρ X₊ X₋ Y₊ Y₋ C₁ C₂ →
    0ℚ ≤ t → 0ℚ ≤ u → 0ℚ ≤ ρ → 0ℚ ≤ w C₁ → 0ℚ ≤ w C₂ →
    saving t u ρ X₊ X₋ Y₊ Y₋ C₁ C₂ ≤ 0ℚ
  no-saving t u ρ X₊ X₋ Y₊ Y₋ C₁ C₂ ht hu hr h₁ h₂ =
    Q.≤-trans (Q.≤-reflexive (saving-formula t u ρ X₊ X₋ Y₊ Y₋ C₁ C₂))
      (Q.≤-trans (Q.neg-antimono-≤ pos) (Q.≤-reflexive neg0))
    where
      add⁺ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
      add⁺ ha hb = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ ha hb)
      mul⁺ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
      mul⁺ {a} {b} ha hb = Q.nonNegative⁻¹ (a * b)
        {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}
      pos : 0ℚ ≤ (t + u + ρ) * (w C₁ + w C₂)
      pos = mul⁺ (add⁺ (add⁺ ht hu) hr) (add⁺ h₁ h₂)
      neg0 : - 0ℚ ≡ 0ℚ
      neg0 = refl
