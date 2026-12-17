{-# OPTIONS --safe --without-K #-}
-- Transport of arrangement chains along an additive map.
--
-- `∂-hom`: an additive map φ : G′ → G commutes with the deletion boundary, ∂(φ ∘ f) = φ ∘ ∂f.
-- `cycle→`, `boundary→`: cycles and boundary equations map along φ. Applied to φ and to an inverse ψ
-- (a second `Hom` in the opposite direction) they move homology classes both ways.
-- Consumer: the height tower, where the restriction to B = {Σ x = 0} is identified with the tower in R^{d−1}.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.ArrangementTransport {c ℓ c′ ℓ′} (G : AbelianGroup c ℓ) (G′ : AbelianGroup c′ ℓ′) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)

import Algebra.DeletionComplex
import Algebra.DistributiveAcyclic

private
  module A = AbelianGroup G
  module B = AbelianGroup G′
  module D = Algebra.DeletionComplex G
  module D′ = Algebra.DeletionComplex G′
  module DA = Algebra.DistributiveAcyclic G
  module DA′ = Algebra.DistributiveAcyclic G′

record Hom : Set (c ⊔ ℓ ⊔ c′ ⊔ ℓ′) where
  field
    φ : B.Carrier → A.Carrier
    φ-cong : ∀ {x y} → x B.≈ y → φ x A.≈ φ y
    φ-ε : φ B.ε A.≈ A.ε
    φ-∙ : ∀ x y → φ (x B.∙ y) A.≈ (φ x A.∙ φ y)
    φ-⁻¹ : ∀ x → φ (x B.⁻¹) A.≈ (φ x A.⁻¹)

module _ (h : Hom) where
  open Hom h

  ∂-hom : ∀ {n} (f : D′.Chain n) → D.∂ (λ V → φ (f V)) D.≋ (λ V → φ (D′.∂ f V))
  ∂-hom {zero} f [] = A.sym φ-ε
  ∂-hom {suc n} f (false ∷ V) = A.trans (A.∙-congˡ (∂-hom (λ W → f (false ∷ W)) V)) (A.sym (φ-∙ _ _))
  ∂-hom {suc n} f (true ∷ V) = A.trans (A.⁻¹-cong (∂-hom (λ W → f (true ∷ W)) V)) (A.sym (φ-⁻¹ _))

  cycle→ : ∀ {n} (f : D′.Chain n) → DA′.Cycle f → DA.Cycle (λ V → φ (f V))
  cycle→ f cyc V = A.trans (∂-hom f V) (A.trans (φ-cong (cyc V)) φ-ε)

  boundary→ : ∀ {n} (f b : D′.Chain n) → D′.∂ b D′.≋ f → D.∂ (λ V → φ (b V)) D.≋ (λ V → φ (f V))
  boundary→ f b e V = A.trans (∂-hom b V) (φ-cong (e V))
