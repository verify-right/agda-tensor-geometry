{-# OPTIONS --safe --without-K #-}
-- The three single-leg flattening ranks are semiring homomorphisms to (ℕ, ≡).
--
-- On the semiring of three-leg tensors, equality is restriction equivalence. From S ≃ T one has
-- S ≲ T and T ≲ S, so monotonicity of ρᵢ and antisymmetry of ≤ on ℕ give ρᵢ S ≡ ρᵢ T.
-- Addition, multiplication, zero and one are `ρᵢ-⊞`, `ρᵢ-⊗`, `ρᵢ-𝟘` and `ρᵢ-𝟙`.
-- `IsSemiringHomomorphism` asks for these four laws and this congruence. It does not ask for
-- function extensionality.
-- Source: Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988), §2,
-- https://doi.org/10.1515/crll.1988.384.102.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.TensorStrassenCutHom {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Algebra.Morphism.Structures using (IsSemiringHomomorphism)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Properties using (≤-antisym; +-*-commutativeSemiring)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Arithmetic.TensorRestrictionSemiring (CommutativeRing.commutativeSemiring Field) 3
  using (tensorSemiring; PTensor; _≃_; forth; back)
open import Arithmetic.TensorStrassenNat (CommutativeRing.commutativeSemiring Field) using (_≲_)
open import Arithmetic.TensorStrassenCut isField inverse nontrivial
  using ( ρ₀; ρ₁; ρ₂
        ; ρ₀-mono; ρ₁-mono; ρ₂-mono
        ; ρ₀-⊞; ρ₁-⊞; ρ₂-⊞
        ; ρ₀-⊗; ρ₁-⊗; ρ₂-⊗
        ; ρ₀-𝟙; ρ₁-𝟙; ρ₂-𝟙
        ; ρ₀-𝟘; ρ₁-𝟘; ρ₂-𝟘 )

private
  TSR = tensorSemiring
  ℕSR = +-*-commutativeSemiring

-- Restriction equivalence is equality of ranks, by monotonicity both ways.
ρ-cong : (ρ : PTensor → ℕ) → (∀ {S T} → S ≲ T → ρ S N.≤ ρ T) → ∀ {S T} → S ≃ T → ρ S ≡ ρ T
ρ-cong ρ mono e = ≤-antisym (mono (back e)) (mono (forth e))

ρ₀-hom : IsSemiringHomomorphism (CommutativeSemiring.rawSemiring TSR) (CommutativeSemiring.rawSemiring ℕSR) ρ₀
ρ₀-hom = record
  { isNearSemiringHomomorphism = record
    { +-isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = ρ-cong ρ₀ ρ₀-mono }
        ; homo = ρ₀-⊞ }
      ; ε-homo = ρ₀-𝟘 }
    ; *-homo = ρ₀-⊗ }
  ; 1#-homo = ρ₀-𝟙 }

ρ₁-hom : IsSemiringHomomorphism (CommutativeSemiring.rawSemiring TSR) (CommutativeSemiring.rawSemiring ℕSR) ρ₁
ρ₁-hom = record
  { isNearSemiringHomomorphism = record
    { +-isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = ρ-cong ρ₁ ρ₁-mono }
        ; homo = ρ₁-⊞ }
      ; ε-homo = ρ₁-𝟘 }
    ; *-homo = ρ₁-⊗ }
  ; 1#-homo = ρ₁-𝟙 }

ρ₂-hom : IsSemiringHomomorphism (CommutativeSemiring.rawSemiring TSR) (CommutativeSemiring.rawSemiring ℕSR) ρ₂
ρ₂-hom = record
  { isNearSemiringHomomorphism = record
    { +-isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = ρ-cong ρ₂ ρ₂-mono }
        ; homo = ρ₂-⊞ }
      ; ε-homo = ρ₂-𝟘 }
    ; *-homo = ρ₂-⊗ }
  ; 1#-homo = ρ₂-𝟙 }
