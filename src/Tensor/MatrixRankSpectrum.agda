{-# OPTIONS --safe --without-K #-}
-- Matrices over 𝔽_q form a restriction algebra, and rank is a `Spectrum` of it.
--
-- A ≲ B when A = L·B·R, ⊠ is the Kronecker product and ⟨n⟩ is the n×n identity.  The laws are those of
-- `Tensor.CutSpectrum`; rank decides ≲, so the laws of ⟨n⟩ follow from rank ⟨n⟩ = n.
-- The general results on spectra apply to matrices, for example `Spectrum.growth` and
-- `Tensor.SpectrumComposition.F-product`.  Flattening ranks of tensors are pullbacks of this spectrum
-- (`Tensor.FlatteningRankProduct`).
-- Reference: Strassen, "The asymptotic spectrum of tensors" (1988), doi:10.1515/crll.1988.384.102.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.MatrixRankSpectrum {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_; _*_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong₂; subst₂)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)
open import Tensor.CutSpectrum isField inverse nontrivial using (≼-refl; ≼-trans; ⊗-mono)
open import Tensor.CutRestrictionSemiring isField inverse nontrivial using (Mat; ρ; _≲_; _⊠_; ρ-*; ρ-1; ≲-ρ; ρ-≲; ≈ρ)
open import Tensor.RestrictionSpectrum using (RestrictionAlgebra; OrderedMonoid; Spectrum)

ℕ-monoid : OrderedMonoid
ℕ-monoid = record
  { V = ℕ ; _≤ᵥ_ = _≤_ ; ≤-refl = NP.≤-refl ; ≤-trans = NP.≤-trans ; ≤-antisym = NP.≤-antisym
  ; 𝟏 = 1 ; _·_ = _*_ ; identityˡ = NP.*-identityˡ ; identityʳ = NP.*-identityʳ ; ·-mono = NP.*-mono-≤ }

identity : ℕ → Mat
identity n = n , n , Id n

private
  identity-mul : ∀ m n → ρ (identity m ⊠ identity n) ≡ ρ (identity (m * n))
  identity-mul m n = trans (ρ-* (identity m) (identity n))
    (trans (cong₂ _*_ (rank-identity m) (rank-identity n)) (sym (rank-identity (m * n))))

matrixAlgebra : RestrictionAlgebra
matrixAlgebra = record
  { Tensor    = Mat
  ; _≲_       = _≲_
  ; ≲-refl    = λ {x} → ≼-refl (proj₂ (proj₂ x))
  ; ≲-trans   = ≼-trans
  ; ⟨_⟩       = identity
  ; _⊠_       = _⊠_
  ; unit-mono = λ {m} {n} le → ρ-≲ (identity m) (identity n) (subst₂ _≤_ (sym (rank-identity m)) (sym (rank-identity n)) le)
  ; unit-mul  = λ m n → proj₁ (≈ρ {identity m ⊠ identity n} {identity (m * n)} (identity-mul m n))
  ; unit-mul⁻ = λ m n → proj₂ (≈ρ {identity m ⊠ identity n} {identity (m * n)} (identity-mul m n))
  ; ⊠-mono    = ⊗-mono
  }

rankSpectrum : Spectrum matrixAlgebra ℕ-monoid
rankSpectrum = record { F = ρ ; F-mono = λ {x} {y} → ≲-ρ x y ; F-mul = ρ-* ; F-one = ρ-1 }
