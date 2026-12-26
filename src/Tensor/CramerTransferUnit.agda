{-# OPTIONS --safe --without-K #-}
-- Cramer transfer for scale-invariant (admissible) functionals: the cost is 1.
--
-- Result.  Every `AdmissibleFunctional` A is a `GradedFunctional` with coefficient cost
-- w ≡ 1 (`Tensor.GradedTransfer.admissible`), because (iv) F(α • T) = F T makes scaling
-- free.  Applying `Tensor.CramerTransfer.cramer-transfer` with cost ≡ 1 gives, for any map
-- `frac : ℤ → ℤ → Scalar` (the scalar "p/q") and any Cramer solution of α·S = v,
--     F(B^⊗m) ≤ (Σᵢ F Cᵢ)^m      for all m,
-- with no dependence on the heights of the coefficients Nᵢ/d.  The hypothesis `w-height`
-- of `cramer-transfer` is discharged by `≤-refl` (1 ≤ 1).
--
-- What this does and does not give.  A nontrivial cost w is needed only for height-like
-- observations, which are not admissible (`Tensor.AdmissibleHeightExample`: H(2•1) = 2 ≠ 1).
-- Their cost law (iv′) with w = height-based cost is not instantiated here; no concrete
-- non-admissible `GradedFunctional` with a computed cost is given.  The scalar type of an
-- admissible functional is abstract, so `frac` is an arbitrary parameter; the Nonzero
-- hypotheses on the coefficients Nᵢ/d stay explicit inputs.
module Tensor.CramerTransferUnit where

open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
import Tensor.GradedTransfer as GT
import Tensor.CramerTransfer as CR
open import Data.Nat.Base using (ℕ; suc; _*_; _≤_; _^_)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; *-identityˡ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; ∣_∣)
open import Relation.Binary.PropositionalEquality using (sym; cong)
import Data.Integer.Properties as ℤP
open import Matrix.Determinant ℤP.+-*-commutativeRing using (det; Row)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ℤP.+-*-commutativeRing) using (Matrix)
open import Matrix.IntegerCramer using (numerator)

module _ (A : AdmissibleFunctional) (frac : ℤ → ℤ → AdmissibleFunctional.Scalar A) where
  open AdmissibleFunctional A
  open import Tensor.CertificateTransfer A using (_⊗^_)
  private Γ = GT.admissible A

  admissible-cramer-transfer : ∀ {k dim} (S : Matrix (suc k) (suc k)) (v : Row (suc k)) {H a : ℕ}
    (bs : ∀ i j → ∣ S i j ∣ ≤ H) (bv : ∀ j → ∣ v j ∣ ≤ H) →
    (suc k * (H * H)) ^ suc k ≤ a * a →
    (Cs : Fin (suc k) → Pow dim) {B : Pow dim} →
    (∀ i → Nonzero (frac (numerator S v i) (det S))) →
    B ≈ CR.⨁ A Γ k (λ i → frac (numerator S v i) (det S) • Cs i) →
    ∀ m → F (B ⊗^ m) ≤ CR.total A Γ k Cs ^ m
  admissible-cramer-transfer {k} {dim} S v {H} {a} bs bv le Cs {B} nz e m =
    ≤-trans′ (CR.cramer-transfer A Γ frac (λ _ → 1) (λ _ _ _ _ _ → ≤-refl) {k} {dim} S v {H} {a} bs bv le Cs {B} nz e m)
             (≤-reflexive (cong (_^ m) (*-identityˡ (CR.total A Γ k Cs))))
    where open import Data.Nat.Properties using () renaming (≤-trans to ≤-trans′)
