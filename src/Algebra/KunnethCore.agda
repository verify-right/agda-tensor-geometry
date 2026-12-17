{-# OPTIONS --safe --without-K #-}
-- The Künneth contraction from two contractions onto zero differentials and a sign matrix.
--
-- Given linear square-zero d₁ on Rᵃ, d₂ on Rᵇ, linear special contractions Kᵢ onto (R^{mᵢ}, dNᵢ) with dNᵢ = 0, and a
-- matrix σ with σσ = 1 anticommuting with d₁ and with the homotopy of K₁, the tensor differential d₁ ⊗ 1 + σ ⊗ d₂ on
-- R^{a·b} has a special contraction onto (R^{m₁·m₂}, 0) (`contraction`, `vanish`) with ι = ι₁ ⊗ ι₂, π = π₁ ⊗ π₂.
-- Instances: graded complexes with σ = (−1)^deg (`Algebra.FieldKunneth`); characteristic two with σ = 1
-- (`Algebra.Char2Kunneth`). Any commutative ring R.
-- Reference: C. A. Weibel, An Introduction to Homological Algebra, Cambridge University Press, 1994, Theorem 3.6.3;
-- contraction form after TauCeti `Algebra/Homology/Contraction/TensorProduct.lean`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module Algebra.KunnethCore {c ℓ} (R : CommutativeRing c ℓ) (a b : ℕ) where

open CommutativeRing R hiding (_*_)
open import Data.Nat.Base using (_*_)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction; _∘ₐ_)
open import Algebra.MatrixContraction R using (V; act; act-·; act-cong; act-0)
import Algebra.MatrixContraction R as MC
open import Algebra.LinearMap R using (Linear; LinearContraction; matrixOf)
import Algebra.ContractionMatrices R as CM
import Algebra.TensorContraction R a b as TC
import Matrix.SquareRing as SR
open import Algebra.Bundles using (Ring)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; ⊗-cong)
open import Matrix.KroneckerRing R using (_⊞_)

module Core (d₁ : AddMap (V a) (V a)) (l₁ : Linear d₁) (dd₁ : ∀ x i → (d₁ ⟨$⟩ (d₁ ⟨$⟩ x)) i ≈ 0#)
         (d₂ : AddMap (V b) (V b)) (l₂ : Linear d₂) (dd₂ : ∀ x i → (d₂ ⟨$⟩ (d₂ ⟨$⟩ x)) i ≈ 0#)
         {m₁ m₂ : ℕ} {dN₁ : AddMap (V m₁) (V m₁)} {dN₂ : AddMap (V m₂) (V m₂)}
         (K₁ : SpecialContraction (V a) (V m₁) d₁ dN₁) (L₁ : LinearContraction K₁) (vanish₁ : ∀ y i → (dN₁ ⟨$⟩ y) i ≈ 0#)
         (K₂ : SpecialContraction (V b) (V m₂) d₂ dN₂) (L₂ : LinearContraction K₂) (vanish₂ : ∀ y i → (dN₂ ⟨$⟩ y) i ≈ 0#)
         (σ : Matrix a a) (σσ : (σ · σ) ≋ I)
         (σd₁ : ((σ · matrixOf d₁) ⊞ (matrixOf d₁ · σ)) ≋ (λ _ _ → 0#))
         (σh₁ : ((σ · matrixOf (SpecialContraction.h K₁)) ⊞ (matrixOf (SpecialContraction.h K₁) · σ)) ≋ (λ _ _ → 0#)) where
  module C₁ = CM.Of K₁ l₁ L₁
  module C₂ = CM.Of K₂ l₂ L₂

  -- Inclusion and projection of the tensor contraction.
  ι : Matrix (a * b) (m₁ * m₂)
  ι = C₁.Ι ⊗ C₂.Ι
  π : Matrix (m₁ * m₂) (a * b)
  π = C₁.Π ⊗ C₂.Π

  private
    DD₁ = C₁.DD dd₁
    DD₂ = C₂.DD dd₂
    module Hm′ = TC.Homotopy C₁.D C₁.H σ C₂.D C₂.H DD₁ σσ σd₁ σh₁
    module Sq = TC.Square C₁.D C₁.H σ C₂.H C₁.HH C₁.HDH C₂.HH σh₁
    module Fu = TC.Full C₁.D C₁.H σ C₂.D C₂.H DD₁ C₁.HH C₁.HDH C₂.HH C₂.HDH σσ σd₁ σh₁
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

    ιπ₁ : (C₁.Ι · C₁.Π) ≋ Hm′.e₁
    ιπ₁ = sub (C₁.Ι · C₁.Π) (C₁.D · C₁.H) (C₁.H · C₁.D) C₁.split
    ιπ₂ : (C₂.Ι · C₂.Π) ≋ Hm′.e₂
    ιπ₂ = sub (C₂.Ι · C₂.Π) (C₂.D · C₂.H) (C₂.H · C₂.D) C₂.split

    w : Matrix (a * b) (a * b)
    w = (Hm′.dT · Hm′.hT) ⊞ (Hm′.hT · Hm′.dT)

    split : ((ι · π) ⊞ w) ≋ I
    split i j = trans (+-congʳ (trans (Kn.ιπ i j) (trans (⊗-cong {a} {a} {b} {b} {C₁.Ι · C₁.Π} {Hm′.e₁} {C₂.Ι · C₂.Π} {Hm′.e₂} ιπ₁ ιπ₂ i j)
                      (sym (Hm′.tensor-homotopy i j)))))
      (trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseˡ _)) (+-identityʳ _)))

  -- The tensor differential d₁ ⊗ 1 + σ ⊗ d₂ (as a matrix) and its contraction onto R^{m₁ m₂}.
  dT : Matrix (a * b) (a * b)
  dT = Hm′.dT

  contraction : SpecialContraction (V (a * b)) (V (m₁ * m₂)) (act dT) (act π ∘ₐ (act dT ∘ₐ act ι))
  contraction = MC.contraction Hm′.dT Hm′.hT ι π (TC.d² C₁.D σ C₂.D DD₁ DD₂ σσ σd₁) Kn.πι split Sq.h² Fu.hdh

  vanish : ∀ y i → ((act π ∘ₐ (act dT ∘ₐ act ι)) ⟨$⟩ y) i ≈ 0#
  vanish y i = trans (AddMap.cong (act π) (λ i′ → act-· dT ι y i′) i)
    (trans (act-· π (dT · ι) y i)
      (trans (act-cong {A = π · (dT · ι)} {B = λ _ _ → 0#} (Kn.kunneth (C₁.ΠDΙ vanish₁) (C₂.ΠDΙ vanish₂)) y i)
        (act-0 {m = m₁ * m₂} y i)))

  module Hm = Hm′
