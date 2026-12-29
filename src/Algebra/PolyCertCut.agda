{-# OPTIONS --safe --without-K #-}
-- Elimination of one cut in a polynomial refutation, as an identity in any commutative ring K
-- (instantiated by signed polynomials, i.e. pairs of `Algebra.PolyCertSyntax` polynomials).
-- Children of a cut on f carry certificates
--     −d₁ = P + D·f      and      −d₂ = Q − E·f.
-- Cross multiplication gives  −(d₁·E + d₂·D) = E·P + D·Q  with no division by D + E; the
-- cut f disappears.  Nonnegativity of D, E and membership of P, Q in the parent cone, and the
-- constant W(1) > 0 for W = d₁E + d₂D, are separate facts about polynomials.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (Eliminate one cut; integer implementation).
module Algebra.PolyCertCut where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Construct.Zero using ()
open import Data.Maybe.Base using (nothing)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)

module _ {c ℓ} (K : CommutativeRing c ℓ) where
  open CommutativeRing K
  open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿anti-homo-+)
  open import Relation.Binary.Reasoning.Setoid setoid
  open import Tactic.RingSolver.NonReflective (fromCommutativeRing K (λ _ → nothing)) using (solve; _⊜_; _⊗_; _⊕_)

  private
    neg-scale : ∀ a x → (- (a * x)) ≈ (x * (- a))
    neg-scale a x = trans (-‿distribˡ-* a x) (trans (*-comm (- a) x) refl)

  merge-identity : ∀ (d₁ d₂ P Q D E f : Carrier) →
    (- d₁) ≈ (P + D * f) → (- d₂) ≈ (Q - (E * f)) →
    (- (d₁ * E + d₂ * D)) ≈ (E * P + D * Q)
  merge-identity d₁ d₂ P Q D E f h₁ h₂ = begin
    - (d₁ * E + d₂ * D)                    ≈⟨ trans (-‿anti-homo-+ (d₁ * E) (d₂ * D)) (+-comm _ _) ⟩
    - (d₁ * E) + - (d₂ * D)                ≈⟨ +-cong (neg-scale d₁ E) (neg-scale d₂ D) ⟩
    E * (- d₁) + D * (- d₂)                ≈⟨ +-cong (*-congˡ h₁) (*-congˡ h₂) ⟩
    E * (P + D * f) + D * (Q - (E * f))    ≈⟨ solve 6 (λ e p d q g y → (e ⊗ (p ⊕ d ⊗ g) ⊕ d ⊗ (q ⊕ y)) ⊜ ((e ⊗ p ⊕ d ⊗ q) ⊕ d ⊗ (e ⊗ g ⊕ y))) refl E P D Q f (- (E * f)) ⟩
    (E * P + D * Q) + D * ((E * f) + (- (E * f))) ≈⟨ +-cong refl (trans (*-congˡ (-‿inverseʳ (E * f))) (zeroʳ D)) ⟩
    (E * P + D * Q) + 0#                   ≈⟨ +-identityʳ _ ⟩
    E * P + D * Q                          ∎
