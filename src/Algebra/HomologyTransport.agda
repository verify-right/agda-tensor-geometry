{-# OPTIONS --safe --without-K #-}
-- Homology transports along an isomorphism of arrangements.
--
-- φ : G′ → G and ψ : G → G′ additive (`ArrangementTransport.Hom`), with φ landing in X and in Aᵢ on A′ᵢ,
-- ψ mapping X into X′ and Aᵢ into A′ᵢ, ψ φ = id and φ ψ = id on X. Then `transport`: if (X′; A′) has homology Z
-- via λ′, then (X; A) has homology Z via f ↦ λ′(ψ ∘ f).
open import Algebra.Bundles using (AbelianGroup)
module Algebra.HomologyTransport {c ℓ c′ ℓ′} (G : AbelianGroup c ℓ) (G′ : AbelianGroup c′ ℓ′) where

open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
open import Relation.Binary.Bundles using (Setoid)
import Algebra.DeletionComplex
import Algebra.ConeTransfer
import Algebra.HomologyIs
import Algebra.ArrangementTransport

private
  module A = AbelianGroup G
  module B = AbelianGroup G′
  module D = Algebra.DeletionComplex G
  module D′ = Algebra.DeletionComplex G′
  module C = Algebra.ConeTransfer G
  module C′ = Algebra.ConeTransfer G′
  module H = Algebra.HomologyIs G
  module H′ = Algebra.HomologyIs G′
  module T = Algebra.ArrangementTransport G G′
  module T′ = Algebra.ArrangementTransport G′ G

module _ {p p′ z ℓz : Level} {n} (X : D.Subgroup p) (As : Fin n → D.Subgroup p)
         (X′ : D′.Subgroup p′) (As′ : Fin n → D′.Subgroup p′)
         (φ : T.Hom) (ψ : T′.Hom)
         (φ-X : ∀ y → D.member X (T.Hom.φ φ y))
         (φ-A : ∀ i {y} → D′.member (As′ i) y → D.member (As i) (T.Hom.φ φ y))
         (ψ-X : ∀ {x} → D.member X x → D′.member X′ (T′.Hom.φ ψ x))
         (ψ-A : ∀ i {x} → D.member (As i) x → D′.member (As′ i) (T′.Hom.φ ψ x))
         (ψφ : ∀ y → T′.Hom.φ ψ (T.Hom.φ φ y) B.≈ y)
         (φψ : ∀ {x} → D.member X x → T.Hom.φ φ (T′.Hom.φ ψ x) A.≈ x)
         (Z : Setoid z ℓz) (0Z : Setoid.Carrier Z) where
  private
    f→ = T.Hom.φ φ
    f← = T′.Hom.φ ψ
    in← : ∀ {b} → C.Chain-in X As b → C′.Chain-in X′ As′ (λ V → f← (b V))
    in← m V = ψ-X (proj₁ (m V)) , λ i e → ψ-A i (proj₂ (m V) i e)
    in→ : ∀ {b} → C′.Chain-in X′ As′ b → C.Chain-in X As (λ V → f→ (b V))
    in→ m V = φ-X _ , λ i e → φ-A i (proj₂ (m V) i e)

  transport : H′.HomologyIs X′ As′ Z 0Z → H.HomologyIs X As Z 0Z
  transport h = record
    { λ′ = λ f → L.λ′ (λ V → f← (f V))
    ; λ-cong = λ e → L.λ-cong (λ V → T′.Hom.φ-cong ψ (e V))
    ; bd→0 = λ f f-in f-cyc b b-in b-∂ →
        L.bd→0 (λ V → f← (f V)) (in← f-in) (T′.cycle→ ψ f f-cyc) (λ V → f← (b V)) (in← b-in) (T′.boundary→ ψ f b b-∂)
    ; 0→bd = λ f f-in f-cyc zr →
        let r = L.0→bd (λ V → f← (f V)) (in← f-in) (T′.cycle→ ψ f f-cyc) zr in
        (λ V → f→ (proj₁ r V)) , in→ (proj₁ (proj₂ r)) ,
        λ V → A.trans (T.boundary→ φ _ (proj₁ r) (proj₂ (proj₂ r)) V) (φψ (proj₁ (f-in V)))
    ; onto = λ x →
        let o = L.onto x in
        (λ V → f→ (proj₁ o V)) , in→ (proj₁ (proj₂ o)) , T.cycle→ φ (proj₁ o) (proj₁ (proj₂ (proj₂ o))) ,
        Setoid.trans Z (L.λ-cong (λ V → ψφ (proj₁ o V))) (proj₂ (proj₂ (proj₂ o))) }
    where module L = H′.HomologyIs h
