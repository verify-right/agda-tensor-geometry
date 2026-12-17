{-# OPTIONS --safe --without-K #-}
-- Künneth over a discrete field, with explicit contraction.
--
-- Let d₁ on Rᵃ and d₂ on Rᵇ be linear, square-zero and of degree +1 for gradings δ₁, δ₂. Graded recursive
-- cancellation (`Algebra.GradedRecursiveCancellation.reduce-graded`) contracts each onto (R^{mᵢ}, 0). Their matrices
-- (`Algebra.ContractionMatrices`) and the sign matrix σ = diag((−1)^{δ₁}) (`Algebra.GradingSign`) satisfy the
-- hypotheses of `Algebra.TensorContraction`, so the tensor differential d = d₁ ⊗ 1 + σ ⊗ d₂ on R^{a·b} has a special
-- contraction onto (R^{m₁·m₂}, 0) (`contraction`, `vanish`): H(C₁ ⊗ C₂) ≅ H(C₁) ⊗ H(C₂), with inclusion ι₁ ⊗ ι₂,
-- projection π₁ ⊗ π₂ and homotopy h₁ ⊗ 1 + e₁σ ⊗ h₂ (e₁ = 1 − d₁h₁ − h₁d₁). Explicit representatives, boundary
-- witnesses and class coordinates: `Algebra.SpecialContraction.Homology`.
-- Reference: C. A. Weibel, An Introduction to Homological Algebra, Cambridge University Press, 1994, Theorem 3.6.3
-- (Künneth formula); the contraction form follows TauCeti `Algebra/Homology/Contraction/TensorProduct.lean`.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; ¬_)
open import Data.Product.Base using (Σ-syntax)
open import Data.Nat.Base using (ℕ)
module Algebra.FieldKunneth {c ℓ} (R : CommutativeRing c ℓ)
  (_≟0 : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (inverse : ∀ a → ¬ CommutativeRing._≈_ R a (CommutativeRing.0# R) →
             Σ[ b ∈ CommutativeRing.Carrier R ] CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.1# R))
  (a b : ℕ) where

open CommutativeRing R hiding (_*_)
open import Data.Nat.Base using (_*_)
open import Data.Integer.Base using (pred) renaming (suc to sucℤ)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction; _∘ₐ_)
open import Algebra.MatrixContraction R using (V; act; act-·; act-cong; act-0)
import Algebra.MatrixContraction R as MC
open import Algebra.LinearMap R using (Linear; matrixOf)
open import Algebra.Graded R using (Deg; Homog; GradedContraction)
open import Algebra.GradingSign R using (Σ; ΣΣ; Σ-anti; sgn-suc; sgn-pred)
open import Algebra.RecursiveCancellation R _≟0 inverse using (GradedReduced)
open import Algebra.GradedRecursiveCancellation R _≟0 inverse using (reduce-graded)
import Algebra.ContractionMatrices R as CM
import Algebra.TensorContraction R a b as TC
import Matrix.SquareRing as SR
open import Algebra.Bundles using (Ring)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; ⊗-cong)
open import Matrix.KroneckerRing R using (_⊞_)

module _ (d₁ : AddMap (V a) (V a)) (δ₁ : Deg a) (l₁ : Linear d₁) (hd₁ : Homog δ₁ δ₁ sucℤ d₁)
         (dd₁ : ∀ x i → (d₁ ⟨$⟩ (d₁ ⟨$⟩ x)) i ≈ 0#)
         (d₂ : AddMap (V b) (V b)) (δ₂ : Deg b) (l₂ : Linear d₂) (hd₂ : Homog δ₂ δ₂ sucℤ d₂)
         (dd₂ : ∀ x i → (d₂ ⟨$⟩ (d₂ ⟨$⟩ x)) i ≈ 0#) where
  r₁ : GradedReduced a d₁ δ₁
  r₁ = reduce-graded a δ₁ d₁ l₁ hd₁ dd₁
  r₂ : GradedReduced b d₂ δ₂
  r₂ = reduce-graded b δ₂ d₂ l₂ hd₂ dd₂

  m₁ m₂ : ℕ
  m₁ = GradedReduced.m r₁
  m₂ = GradedReduced.m r₂

  private
    σ = Σ δ₁
    σd₁ : ((σ · matrixOf d₁) ⊞ (matrixOf d₁ · σ)) ≋ (λ _ _ → 0#)
    σd₁ = Σ-anti δ₁ sucℤ sgn-suc d₁ hd₁
    σh₁ : ((σ · matrixOf (SpecialContraction.h (GradedReduced.contraction r₁))) ⊞ (matrixOf (SpecialContraction.h (GradedReduced.contraction r₁)) · σ)) ≋ (λ _ _ → 0#)
    σh₁ = Σ-anti δ₁ pred sgn-pred (SpecialContraction.h (GradedReduced.contraction r₁)) (GradedContraction.h-hom (GradedReduced.graded r₁))

  open import Algebra.KunnethCore R a b using (module Core)
  open Core d₁ l₁ dd₁ d₂ l₂ dd₂ (GradedReduced.contraction r₁) (GradedReduced.linear r₁) (GradedReduced.vanish r₁)
    (GradedReduced.contraction r₂) (GradedReduced.linear r₂) (GradedReduced.vanish r₂) σ (ΣΣ δ₁) σd₁ σh₁ public

  -- The tensor contraction is graded for the product gradings δ₁ ⊗ δ₂ and δN₁ ⊗ δN₂.
  private
    open import Algebra.ProductGrading R
      using (HomogM; act-homog; matrixOf-homog; _⊗δ_; ⊗-homog; homogM-shift; ·-homogM; ⊞-homogM; neg-homogM; I-homogM; Σ-homogM)
    import Data.Integer.Properties as ℤP
    import Relation.Binary.PropositionalEquality as P
    G₁ = GradedReduced.graded r₁
    G₂ = GradedReduced.graded r₂
    δN₁ = GradedReduced.δN r₁
    δN₂ = GradedReduced.δN r₂
    K₁ = GradedReduced.contraction r₁
    K₂ = GradedReduced.contraction r₂

    Ιh₁ : HomogM δN₁ δ₁ (λ a → a) C₁.Ι
    Ιh₁ = matrixOf-homog (SpecialContraction.ι K₁) (GradedContraction.ι-hom G₁)
    Ιh₂ : HomogM δN₂ δ₂ (λ a → a) C₂.Ι
    Ιh₂ = matrixOf-homog (SpecialContraction.ι K₂) (GradedContraction.ι-hom G₂)
    Πh₁ : HomogM δ₁ δN₁ (λ a → a) C₁.Π
    Πh₁ = matrixOf-homog (SpecialContraction.π K₁) (GradedContraction.π-hom G₁)
    Πh₂ : HomogM δ₂ δN₂ (λ a → a) C₂.Π
    Πh₂ = matrixOf-homog (SpecialContraction.π K₂) (GradedContraction.π-hom G₂)
    Dh₁ : HomogM δ₁ δ₁ sucℤ C₁.D
    Dh₁ = matrixOf-homog d₁ hd₁
    Hh₁ : HomogM δ₁ δ₁ pred C₁.H
    Hh₁ = matrixOf-homog (SpecialContraction.h K₁) (GradedContraction.h-hom G₁)
    Hh₂ : HomogM δ₂ δ₂ pred C₂.H
    Hh₂ = matrixOf-homog (SpecialContraction.h K₂) (GradedContraction.h-hom G₂)

    DH HD : Matrix a a
    DH = C₁.D · C₁.H
    HD = C₁.H · C₁.D
    nDH nHD : Matrix a a
    nDH i j = - DH i j
    nHD i j = - HD i j
    eh₁ : HomogM δ₁ δ₁ (λ a → a) Hm.e₁
    eh₁ = ⊞-homogM {δ = δ₁} {δ′ = δ₁} {s = λ a → a} (I ⊞ nDH) nHD
            (⊞-homogM {δ = δ₁} {δ′ = δ₁} {s = λ a → a} I nDH (I-homogM δ₁)
              (neg-homogM {δ = δ₁} {δ′ = δ₁} {s = λ a → a} DH (homogM-shift {δ = δ₁} {δ′ = δ₁} {s = λ a → sucℤ (pred a)} {M = DH} ℤP.suc-pred (·-homogM {δ = δ₁} {δ′ = δ₁} {δ″ = δ₁} {s = sucℤ} {t = pred} C₁.D C₁.H Dh₁ Hh₁))))
            (neg-homogM {δ = δ₁} {δ′ = δ₁} {s = λ a → a} HD (homogM-shift {δ = δ₁} {δ′ = δ₁} {s = λ a → pred (sucℤ a)} {M = HD} ℤP.pred-suc (·-homogM {δ = δ₁} {δ′ = δ₁} {δ″ = δ₁} {s = pred} {t = sucℤ} C₁.H C₁.D Hh₁ Dh₁)))

    hTh : HomogM (δ₁ ⊗δ δ₂) (δ₁ ⊗δ δ₂) pred Hm.hT
    hTh = ⊞-homogM {δ = δ₁ ⊗δ δ₂} {δ′ = δ₁ ⊗δ δ₂} {s = pred} (C₁.H ⊗ I) ((Hm.e₁ · σ) ⊗ C₂.H)
      (⊗-homog {δ₁ = δ₁} {δ₁′ = δ₁} {δ₂ = δ₂} {δ₂′ = δ₂} {s = pred} {t = λ a → a} {u = pred} C₁.H I Hh₁ (I-homogM δ₂) (λ a b → P.sym (ℤP.pred-+ a b)))
      (⊗-homog {δ₁ = δ₁} {δ₁′ = δ₁} {δ₂ = δ₂} {δ₂′ = δ₂} {s = λ a → a} {t = pred} {u = pred} (Hm.e₁ · σ) C₂.H (·-homogM {δ = δ₁} {δ′ = δ₁} {δ″ = δ₁} {s = λ a → a} {t = λ a → a} Hm.e₁ σ eh₁ (Σ-homogM δ₁)) Hh₂ (λ a b → P.sym (ℤP.+-pred a b)))

  graded : GradedContraction contraction (δ₁ ⊗δ δ₂) (δN₁ ⊗δ δN₂)
  graded = record
    { ι-hom = act-homog ι (⊗-homog {δ₁ = δN₁} {δ₁′ = δ₁} {δ₂ = δN₂} {δ₂′ = δ₂} {s = λ a → a} {t = λ a → a} {u = λ a → a} C₁.Ι C₂.Ι Ιh₁ Ιh₂ (λ a b → P.refl))
    ; π-hom = act-homog π (⊗-homog {δ₁ = δ₁} {δ₁′ = δN₁} {δ₂ = δ₂} {δ₂′ = δN₂} {s = λ a → a} {t = λ a → a} {u = λ a → a} C₁.Π C₂.Π Πh₁ Πh₂ (λ a b → P.refl))
    ; h-hom = act-homog Hm.hT hTh }
