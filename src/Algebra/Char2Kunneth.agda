{-# OPTIONS --safe --without-K #-}
-- Künneth for ungraded (single-sector) complexes in characteristic two.
--
-- Over a discrete field with 1 + 1 = 0, square-zero linear d₁ on Rᵃ and d₂ on Rᵇ need no grading: σ = 1 anticommutes
-- with everything since x + x = 0. Recursive cancellation (`Algebra.RecursiveCancellation.reduce`) and the Künneth core
-- (`Algebra.KunnethCore`) give a contraction of ∂ = d₁ ⊗ 1 + 1 ⊗ d₂ onto (R^{m₁·m₂}, 0): the single-sector homological
-- product has logical dimension k = H₁ H₂ (Bravyi–Hastings, atg_11 §2). In odd characteristic the unsigned sum is not
-- square-zero in general; use the grading involution (`Algebra.FieldKunneth`).
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; ¬_)
open import Data.Product.Base using (Σ-syntax)
open import Data.Nat.Base using (ℕ)
module Algebra.Char2Kunneth {c ℓ} (R : CommutativeRing c ℓ)
  (_≟0 : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (inverse : ∀ a → ¬ CommutativeRing._≈_ R a (CommutativeRing.0# R) →
             Σ[ b ∈ CommutativeRing.Carrier R ] CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.1# R))
  (char2 : CommutativeRing._≈_ R (CommutativeRing._+_ R (CommutativeRing.1# R) (CommutativeRing.1# R)) (CommutativeRing.0# R))
  (a b : ℕ) where

open CommutativeRing R hiding (_*_)
open CommutativeRing R using () renaming (_*_ to _×_)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction)
open import Algebra.MatrixContraction R using (V)
open import Algebra.LinearMap R using (Linear; matrixOf)
open import Algebra.RecursiveCancellation R _≟0 inverse using (Reduced; reduce)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ·-identityˡ; ·-identityʳ)
open import Matrix.KroneckerRing R using (_⊞_)

-- x + x = 0.
double : ∀ x → x + x ≈ 0#
double x = trans (+-cong (sym (*-identityˡ x)) (sym (*-identityˡ x))) (trans (sym (distribʳ x 1# 1#)) (trans (*-congʳ char2) (zeroˡ x)))

private
  anti : ∀ {n} (M : Matrix n n) → ((I · M) ⊞ (M · I)) ≋ (λ _ _ → 0#)
  anti M i j = trans (+-cong (·-identityˡ M i j) (·-identityʳ M i j)) (double (M i j))

module Product (d₁ : AddMap (V a) (V a)) (l₁ : Linear d₁) (dd₁ : ∀ x i → (d₁ ⟨$⟩ (d₁ ⟨$⟩ x)) i ≈ 0#)
         (d₂ : AddMap (V b) (V b)) (l₂ : Linear d₂) (dd₂ : ∀ x i → (d₂ ⟨$⟩ (d₂ ⟨$⟩ x)) i ≈ 0#) where
  r₁ : Reduced a d₁
  r₁ = reduce a d₁ l₁ dd₁
  r₂ : Reduced b d₂
  r₂ = reduce b d₂ l₂ dd₂

  open import Algebra.KunnethCore R a b using (module Core)
  open Core d₁ l₁ dd₁ d₂ l₂ dd₂ (Reduced.contraction r₁) (Reduced.linear r₁) (Reduced.vanish r₁)
    (Reduced.contraction r₂) (Reduced.linear r₂) (Reduced.vanish r₂) I (·-identityˡ I) (anti (matrixOf d₁))
    (anti (matrixOf (SpecialContraction.h (Reduced.contraction r₁)))) public
