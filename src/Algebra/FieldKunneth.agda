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
open import Algebra.LinearMap R using (Linear)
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

  module C₁ = CM.Of (GradedReduced.contraction r₁) l₁ (GradedReduced.linear r₁)
  module C₂ = CM.Of (GradedReduced.contraction r₂) l₂ (GradedReduced.linear r₂)

  -- Inclusion and projection of the tensor contraction.
  ι : Matrix (a * b) (m₁ * m₂)
  ι = C₁.Ι ⊗ C₂.Ι
  π : Matrix (m₁ * m₂) (a * b)
  π = C₁.Π ⊗ C₂.Π

  private
    σ = Σ δ₁
    σd₁ : ((σ · C₁.D) ⊞ (C₁.D · σ)) ≋ (λ _ _ → 0#)
    σd₁ = Σ-anti δ₁ sucℤ sgn-suc d₁ hd₁
    σh₁ : ((σ · C₁.H) ⊞ (C₁.H · σ)) ≋ (λ _ _ → 0#)
    σh₁ = Σ-anti δ₁ pred sgn-pred (SpecialContraction.h (GradedReduced.contraction r₁)) (GradedContraction.h-hom (GradedReduced.graded r₁))
    DD₁ = C₁.DD dd₁
    DD₂ = C₂.DD dd₂
    module Hm = TC.Homotopy C₁.D C₁.H σ C₂.D C₂.H DD₁ (ΣΣ δ₁) σd₁ σh₁
    module Sq = TC.Square C₁.D C₁.H σ C₂.H C₁.HH C₁.HDH C₂.HH σh₁
    module Fu = TC.Full C₁.D C₁.H σ C₂.D C₂.H DD₁ C₁.HH C₁.HDH C₂.HH C₂.HDH (ΣΣ δ₁) σd₁ σh₁
    module Kn = TC.Kunneth {m₁} {m₂} C₁.D σ C₂.D C₁.Ι C₁.Π C₂.Ι C₂.Π C₁.ΠΙ C₂.ΠΙ
    module Ma = Ring (SR.Mat R a)
    module Mb = Ring (SR.Mat R b)
    module Big = Ring (SR.Mat R (a * b))

    -- ιπ = 1 − (dh + hd) from x + (y + z) = 1.
    sub : ∀ {n} (x y z : Matrix n n) → (x ⊞ (y ⊞ z)) ≋ I →
      x ≋ (λ i j → ((I i j + - y i j) + - z i j))
    sub x y z e i j = trans (sym (trans (+-cong (+-congʳ (sym (e i j))) refl)
      (trans (+-assoc _ _ _) (trans (+-assoc _ _ _) (trans (+-congˡ (trans (sym (+-assoc _ _ _))
        (trans (+-congʳ (trans (+-comm _ _) (trans (sym (+-assoc _ _ _))
          (trans (+-congʳ (-‿inverseˡ _)) (+-identityˡ _))))) (-‿inverseʳ _)))) (+-identityʳ _)))))) refl

    ιπ₁ : (C₁.Ι · C₁.Π) ≋ Hm.e₁
    ιπ₁ = sub (C₁.Ι · C₁.Π) (C₁.D · C₁.H) (C₁.H · C₁.D) C₁.split
    ιπ₂ : (C₂.Ι · C₂.Π) ≋ Hm.e₂
    ιπ₂ = sub (C₂.Ι · C₂.Π) (C₂.D · C₂.H) (C₂.H · C₂.D) C₂.split

    w : Matrix (a * b) (a * b)
    w = (Hm.dT · Hm.hT) ⊞ (Hm.hT · Hm.dT)

    split : ((ι · π) ⊞ w) ≋ I
    split i j = trans (+-congʳ (trans (Kn.ιπ i j) (trans (⊗-cong {a} {a} {b} {b} {C₁.Ι · C₁.Π} {Hm.e₁} {C₂.Ι · C₂.Π} {Hm.e₂} ιπ₁ ιπ₂ i j)
                      (sym (Hm.tensor-homotopy i j)))))
      (trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseˡ _)) (+-identityʳ _)))

  -- The tensor differential d₁ ⊗ 1 + σ ⊗ d₂ (as a matrix) and its contraction onto R^{m₁ m₂}.
  dT : Matrix (a * b) (a * b)
  dT = Hm.dT

  contraction : SpecialContraction (V (a * b)) (V (m₁ * m₂)) (act dT) (act π ∘ₐ (act dT ∘ₐ act ι))
  contraction = MC.contraction Hm.dT Hm.hT ι π (TC.d² C₁.D σ C₂.D DD₁ DD₂ (ΣΣ δ₁) σd₁) Kn.πι split Sq.h² Fu.hdh

  vanish : ∀ y i → ((act π ∘ₐ (act dT ∘ₐ act ι)) ⟨$⟩ y) i ≈ 0#
  vanish y i = trans (AddMap.cong (act π) (λ i′ → act-· dT ι y i′) i)
    (trans (act-· π (dT · ι) y i)
      (trans (act-cong {A = π · (dT · ι)} {B = λ _ _ → 0#} (Kn.kunneth (C₁.ΠDΙ (GradedReduced.vanish r₁)) (C₂.ΠDΙ (GradedReduced.vanish r₂))) y i)
        (act-0 {m = m₁ * m₂} y i)))
