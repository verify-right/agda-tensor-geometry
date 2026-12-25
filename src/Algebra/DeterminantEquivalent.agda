{-# OPTIONS --safe --without-K #-}
-- Equivalent square matrices (U·A·V = B with U, V invertible, e.g. a column permutation) have associate
-- determinants, because determinants of invertible matrices are units. Hence they have equal π-adic
-- determinant valuation, i.e. equal cokernel length.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.DeterminantEquivalent {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
import Algebra.Solver.CommutativeMonoid as CM
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Equivalence R using (Equivalent; Invertible; left-factor; right-factor; left-invertible; right-invertible; certificate)
open Invertible
open import Matrix.Determinant R using (det; det-mul; det-cong; det-identity)
import Algebra.SmithShape R as SS
open import Algebra.UniformizerValuation R using (Uniformizer; valuation)
open import Algebra.SmithLocalExponents R using (exponent-assoc)

private
  det-unit : ∀ {n} {U : Matrix n n} (u : Invertible U) → det (inverse u) * det U ≈ 1#
  det-unit {n} {U} u = trans (sym (det-mul (inverse u) U)) (trans (det-cong (left u)) (det-identity n))

module _ {n : ℕ} {A B : Matrix n n} (e : Equivalent A B) where
  private
    U = left-factor e ; V = right-factor e
    iU = det (inverse (left-invertible e)) ; iV = det (inverse (right-invertible e))
    eq1 : det B ≈ (det U * det A) * det V
    eq1 = trans (sym (det-cong (certificate e))) (trans (det-mul (U · A) V) (*-congʳ (det-mul U A)))
    uL : iU * det U ≈ 1#
    uL = det-unit (left-invertible e)
    uR : det V * iV ≈ 1#
    uR = trans (*-comm _ _) (det-unit (right-invertible e))
    open CM (CommutativeRing.*-commutativeMonoid R)
    one : det B ≈ det A * (det U * det V)
    one = trans eq1 (solve 3 (λ a b c → (a ⊕ b) ⊕ c ⊜ b ⊕ (a ⊕ c)) refl (det U) (det A) (det V))
    step1 : ((iU * det U) * det A) * (det V * iV) ≈ det A
    step1 = trans (*-cong (*-congʳ uL) uR) (trans (*-congʳ (*-identityˡ (det A))) (*-identityʳ (det A)))
    step2 : ((iU * det U) * det A) * (det V * iV) ≈ ((det U * det A) * det V) * (iU * iV)
    step2 = solve 5 (λ a b c d f → ((a ⊕ b) ⊕ c) ⊕ (d ⊕ f) ⊜ ((b ⊕ c) ⊕ d) ⊕ (a ⊕ f)) refl iU (det U) (det A) (det V) iV
    two : det A ≈ det B * (iU * iV)
    two = trans (sym step1) (trans step2 (*-congʳ (sym eq1)))

  det-equivalent-assoc : (det A SS.∥ det B) × (det B SS.∥ det A)
  det-equivalent-assoc = (det U * det V , one) , (iU * iV , two)

  valuation-equivalent : (U′ : Uniformizer) (a≢0 : ¬ (det A ≈ 0#)) (b≢0 : ¬ (det B ≈ 0#)) →
    valuation U′ (det A) a≢0 P.≡ valuation U′ (det B) b≢0
  valuation-equivalent U′ a≢0 b≢0 with det-equivalent-assoc
  ... | f , g = exponent-assoc U′ a≢0 b≢0 f g
