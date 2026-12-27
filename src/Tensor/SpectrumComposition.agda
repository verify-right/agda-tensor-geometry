{-# OPTIONS --safe --without-K #-}
-- Building spectra from spectra: pullback along a map of restriction algebras, and pointwise product.
--
-- An `AlgebraMap` φ : A → B preserves restriction, and preserves ⊠ and ⟨1⟩ up to restriction in both
-- directions.  Maps compose.  If F is a spectrum on B then F ∘ φ is one on A (`pullback`).  If products in
-- the ordered monoid can be interchanged, as in a commutative monoid, then F · G is a spectrum
-- (`_⊗ˢ_`).  A spectrum sends a product of different tensors to the product of the values (`F-product`);
-- `Spectrum.F-⊗^` is the case of equal factors.
-- A spectrum is a monoidal functor between preorders, so the laws are those of `Shape.Monoidal`.
-- References: Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988),
-- doi:10.1515/crll.1988.384.102; Mac Lane, Categories for the Working Mathematician, 2nd ed., section XI.2.
module Tensor.SpectrumComposition where

open import Data.List.Base using (List; foldr)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong₂)
open import Shape.Fold using (IsHomomorphism)
open import Shape.Monoidal using (hom-foldr; hom-compose; hom-product)
open import Tensor.RestrictionSpectrum

-- Restriction in both directions.
Equivalent : (A : RestrictionAlgebra) → (x y : RestrictionAlgebra.Tensor A) → Set
Equivalent A x y = (x ≲ y) × (y ≲ x)
  where open RestrictionAlgebra A

record AlgebraMap (A B : RestrictionAlgebra) : Set where
  private
    module A = RestrictionAlgebra A
    module B = RestrictionAlgebra B
  field
    φ      : A.Tensor → B.Tensor
    φ-mono : ∀ {x y} → x A.≲ y → φ x B.≲ φ y
    φ-⊠    : IsHomomorphism (Equivalent B) A._⊠_ A.⟨ 1 ⟩ B._⊠_ B.⟨ 1 ⟩ φ

idᴬ : ∀ {A} → AlgebraMap A A
idᴬ {A} = record { φ = λ x → x ; φ-mono = λ p → p ; φ-⊠ = record { φ-ε = ≲-refl , ≲-refl ; φ-∙ = λ _ _ → ≲-refl , ≲-refl } }
  where open RestrictionAlgebra A

infixr 9 _∘ᴬ_
_∘ᴬ_ : ∀ {A B C} → AlgebraMap B C → AlgebraMap A B → AlgebraMap A C
_∘ᴬ_ {C = C} ψ φ = record
  { φ      = λ x → Ψ.φ (Φ.φ x)
  ; φ-mono = λ p → Ψ.φ-mono (Φ.φ-mono p)
  ; φ-⊠    = hom-compose (λ (p , p′) (q , q′) → ≲-trans p q , ≲-trans q′ p′)
      (λ (p , p′) → Ψ.φ-mono p , Ψ.φ-mono p′) Φ.φ-⊠ Ψ.φ-⊠
  }
  where
  module Φ = AlgebraMap φ
  module Ψ = AlgebraMap ψ
  open RestrictionAlgebra C

module _ {A : RestrictionAlgebra} {M : OrderedMonoid} where
  open RestrictionAlgebra A
  open OrderedMonoid M

  homomorphism : (S : Spectrum A M) → IsHomomorphism _≡_ _⊠_ ⟨ 1 ⟩ _·_ 𝟏 (Spectrum.F S)
  homomorphism S = record { φ-ε = Spectrum.F-one S ; φ-∙ = Spectrum.F-mul S }

  fromHomomorphism : (F : Tensor → V) → (∀ {x y} → x ≲ y → F x ≤ᵥ F y) →
    IsHomomorphism _≡_ _⊠_ ⟨ 1 ⟩ _·_ 𝟏 F → Spectrum A M
  fromHomomorphism F F-mono H = record { F = F ; F-mono = F-mono ; F-mul = H.φ-∙ ; F-one = H.φ-ε }
    where module H = IsHomomorphism H

  F-product : (S : Spectrum A M) → ∀ xs → Spectrum.F S (foldr _⊠_ ⟨ 1 ⟩ xs) ≡ foldr (λ x v → Spectrum.F S x · v) 𝟏 xs
  F-product S = hom-foldr (homomorphism S) refl trans (cong₂ _·_)

pullback : ∀ {A B M} → AlgebraMap A B → Spectrum B M → Spectrum A M
pullback φ S = fromHomomorphism (λ x → F (Φ.φ x)) (λ p → F-mono (Φ.φ-mono p))
  (hom-compose trans (λ (p , q) → F-cong p q) Φ.φ-⊠ (homomorphism S))
  where
  module Φ = AlgebraMap φ
  open Spectrum S

module Product {M : OrderedMonoid} (open OrderedMonoid M)
  (interchange : ∀ u v w z → (u · v) · (w · z) ≡ (u · w) · (v · z)) where

  infixr 7 _⊗ˢ_
  _⊗ˢ_ : ∀ {A} → Spectrum A M → Spectrum A M → Spectrum A M
  S ⊗ˢ T = fromHomomorphism (λ x → S.F x · T.F x) (λ p → ·-mono (S.F-mono p) (T.F-mono p))
    (hom-product trans (cong₂ _·_) (identityˡ 𝟏) interchange (homomorphism S) (homomorphism T))
    where
    module S = Spectrum S
    module T = Spectrum T
