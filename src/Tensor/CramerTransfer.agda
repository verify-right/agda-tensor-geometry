{-# OPTIONS --safe --without-K #-}
-- Graded certificate transfer with Cramer coefficients.
--
-- Problem.  `Tensor.GradedTransfer` bounds G(B^⊗m) by x^m for a certificate B ≈ Σᵢ αᵢ • Cᵢ, where
-- x = Σᵢ w αᵢ · G Cᵢ and w is the cost of a coefficient.  When the αᵢ solve a rational linear
-- system, the cost w can be controlled by the height of the solution.
--
-- Setting.  S is an integer (k+1)×(k+1) matrix with det S ≠ 0 and v an integer row, both with
-- entries of absolute value ≤ H.  The solution of α·S = v is αᵢ = Nᵢ/d with d = det S and
-- Nᵢ = `Matrix.IntegerCramer.numerator`; `Matrix.IntegerCramer.cramer-identity` is the identity
-- d·v = Σᵢ Nᵢ·Sᵢ.  `cramer-height` gives |d|, |Nᵢ| ≤ a whenever (n·H²)^n ≤ a², n = k+1.
--
-- Interface.  The scalar of the graded functional is only an abstract type.  The hypothesis
-- `w-height` says that the cost of a fraction p/q is at most `cost a` when |p|, |q| ≤ a.  It is an
-- assumption about the chosen cost w, not a derived fact (for instance w = 2^height).
--
-- Result (`cramer-transfer`).  If B ≈ Σᵢ (Nᵢ/d) • Cᵢ with all coefficients nonzero, then
--     G(B^⊗m) ≤ (cost a · Σᵢ G Cᵢ)^m   for all m.
-- The factor `cost a` depends on n, H and the cost function only, not on m or the Cᵢ.
module Tensor.CramerTransfer where

open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
import Tensor.GradedTransfer as GT
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-mono-≤; *-monoˡ-≤; *-distribˡ-+)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Integer.Base as ℤ using (ℤ; ∣_∣)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (sym)
open import Relation.Binary.Structures using (IsEquivalence)

import Data.Integer.Properties as ℤP
open import Matrix.Determinant ℤP.+-*-commutativeRing using (det; Row)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ℤP.+-*-commutativeRing) using (Matrix)
open import Matrix.IntegerCramer using (numerator; cramer-height)
open import Arithmetic.HeightCalculus using (Bound)

module _ (A : AdmissibleFunctional) (Γ : GT.GradedFunctional A) where
  open AdmissibleFunctional A
  open GT.GradedFunctional Γ
  open GT.Transfer A Γ
  open import Tensor.CertificateTransfer A using (_⊗^_)
  private module E {dim} = IsEquivalence (≈-equiv {dim})

  -- Certificates are invariant under ≈ of the certified tensor.
  DecW-≈ : ∀ {dim} {B B′ : Pow dim} {x} → B ≈ B′ → DecW B′ x → DecW B x
  DecW-≈ e (term α C nz e′) = term α C nz (E.trans e e′)
  DecW-≈ e (plus e′ d₁ d₂) = plus (E.trans e e′) d₁ d₂

  -- Finite sums indexed by Fin (suc k), their mass and their G-total.
  ⨁ : ∀ {dim} k → (Fin (suc k) → Pow dim) → Pow dim
  ⨁ zero f = f fzero
  ⨁ (suc k) f = f fzero ⊞ ⨁ k (λ i → f (fsuc i))

  mass : ∀ {dim} k → (Fin (suc k) → Scalar) → (Fin (suc k) → Pow dim) → ℕ
  mass zero α C = w (α fzero) * G (C fzero)
  mass (suc k) α C = w (α fzero) * G (C fzero) + mass k (λ i → α (fsuc i)) (λ i → C (fsuc i))

  total : ∀ {dim} k → (Fin (suc k) → Pow dim) → ℕ
  total zero C = G (C fzero)
  total (suc k) C = G (C fzero) + total k (λ i → C (fsuc i))

  -- The finite sum of scaled terms is a graded certificate of mass `mass`.
  decw-⨁ : ∀ {dim} k (α : Fin (suc k) → Scalar) (C : Fin (suc k) → Pow dim) → (∀ i → Nonzero (α i)) →
    DecW (⨁ k (λ i → α i • C i)) (mass k α C)
  decw-⨁ zero α C nz = term (α fzero) (C fzero) (nz fzero) (E.refl)
  decw-⨁ (suc k) α C nz = plus (E.refl)
    (term (α fzero) (C fzero) (nz fzero) (E.refl))
    (decw-⨁ k (λ i → α (fsuc i)) (λ i → C (fsuc i)) (λ i → nz (fsuc i)))

  -- A uniform coefficient cost c gives mass ≤ c · total.
  mass-bound : ∀ {dim} k (α : Fin (suc k) → Scalar) (C : Fin (suc k) → Pow dim) {c} → (∀ i → w (α i) ≤ c) →
    mass k α C ≤ c * total k C
  mass-bound zero α C wc = *-monoˡ-≤ _ (wc fzero)
  mass-bound (suc k) α C {c} wc = ≤-trans
    (+-mono-≤ (*-monoˡ-≤ (G (C fzero)) (wc fzero)) (mass-bound k _ _ (λ i → wc (fsuc i))))
    (≤-reflexive (sym (*-distribˡ-+ c (G (C fzero)) (total k (λ i → C (fsuc i))))))

  -- Cramer certificates.  `frac p q` is the scalar p/q.
  module _ (frac : ℤ → ℤ → Scalar) (cost : ℕ → ℕ)
           (w-height : ∀ a p q → ∣ p ∣ ≤ a → ∣ q ∣ ≤ a → w (frac p q) ≤ cost a) where

    cramer-transfer : ∀ {k dim} (S : Matrix (suc k) (suc k)) (v : Row (suc k)) {H a : ℕ}
      (bs : ∀ i j → ∣ S i j ∣ ≤ H) (bv : ∀ j → ∣ v j ∣ ≤ H) →
      (suc k * (H * H)) ^ suc k ≤ a * a →
      (C : Fin (suc k) → Pow dim) {B : Pow dim} →
      (∀ i → Nonzero (frac (numerator S v i) (det S))) →
      B ≈ ⨁ k (λ i → frac (numerator S v i) (det S) • C i) →
      ∀ m → G (B ⊗^ m) ≤ (cost a * total k C) ^ m
    cramer-transfer {k} S v bs bv le C {B} nz e m =
      graded-transfer-≤ (DecW-≈ e (decw-⨁ k α C nz))
        (mass-bound k α C (λ i → w-height _ _ _ (proj₂ h i) (proj₁ h))) m
      where
      α = λ i → frac (numerator S v i) (det S)
      h = cramer-height S v bs bv le
