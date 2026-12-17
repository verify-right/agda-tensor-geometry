{-# OPTIONS --safe --without-K #-}
-- Arrangements with compatible projections are distributive (`Algebra.DistributiveAcyclic.Dist`).
--
-- `Proj X As`: additive maps Pᵢ with Pᵢ x ∈ Aᵢ, Pᵢ fixing Aᵢ, and every Pᵢ preserving X and every Aⱼ.
-- Example: coordinate subspaces of Rⁿ over any ring, with Pᵢ zeroing the coordinates that vanish on Aᵢ.
-- `proj-dist`: Proj X As → Dist X As. Decomposition: if x ∈ X ∩ A₀ and x = Σ bᵢ (bᵢ ∈ X ∩ A_{i+1}),
-- then aᵢ = P₀ bᵢ ∈ X ∩ A₀ ∩ A_{i+1} and Σ aᵢ = P₀ (Σ bᵢ) = P₀ x = x. The restriction uses the projections
-- P_{i+1} ∘ P₀, the deletion the projections P_{i+1}.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.ProjectiveDist {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (_∩_; Dist; Decomp)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (tt)
open import Level using (Level; _⊔_)

module _ {p : Level} where
  Preserves : Subgroup p → (A → A) → Set (c ⊔ p)
  Preserves S f = ∀ {x} → member S x → member S (f x)

  record Proj {n} (X : Subgroup p) (As : Fin n → Subgroup p) : Set (c ⊔ ℓ ⊔ p) where
    field
      P : Fin n → A → A
      P-cong : ∀ i {x y} → x ≈ y → P i x ≈ P i y
      P-ε : ∀ i → P i ε ≈ ε
      P-∙ : ∀ i x y → P i (x ∙ y) ≈ P i x ∙ P i y
      into : ∀ i x → member (As i) (P i x)
      fix : ∀ i {x} → member (As i) x → P i x ≈ x
      pres-X : ∀ i → Preserves X (P i)
      pres-A : ∀ i j → Preserves (As j) (P i)
  open Proj

  private
    P-Σ : ∀ {m} (f : A → A) → f ε ≈ ε → (∀ x y → f (x ∙ y) ≈ f x ∙ f y) → (b : Fin m → A) → f (Σ b) ≈ Σ (λ i → f (b i))
    P-Σ {zero} f fε f∙ b = fε
    P-Σ {suc m} f fε f∙ b = trans (f∙ _ _) (∙-congˡ (P-Σ f fε f∙ (λ i → b (suc i))))

  proj-dist : ∀ {n} (X : Subgroup p) (As : Fin n → Subgroup p) → Proj X As → Dist X As
  proj-dist {zero} X As pr = tt
  proj-dist {suc n} X As pr = decomp , proj-dist (X ∩ As zero) (λ i → As zero ∩ As (suc i)) restr ,
                                       proj-dist X (λ i → As (suc i)) del
    where
    P₀ = P pr zero
    decomp : Decomp X As
    decomp x b x∈X x∈A₀ b∈ x≈ =
      (λ i → P₀ (b i)) ,
      (λ i → pres-X pr zero (proj₁ (b∈ i)) , into pr zero (b i) , pres-A pr zero (suc i) (proj₂ (b∈ i))) ,
      trans (sym (fix pr zero x∈A₀)) (trans (P-cong pr zero x≈) (P-Σ P₀ (P-ε pr zero) (P-∙ pr zero) b))
    restr : Proj (X ∩ As zero) (λ i → As zero ∩ As (suc i))
    restr = record
      { P = λ i x → P pr (suc i) (P₀ x)
      ; P-cong = λ i e → P-cong pr (suc i) (P-cong pr zero e)
      ; P-ε = λ i → trans (P-cong pr (suc i) (P-ε pr zero)) (P-ε pr (suc i))
      ; P-∙ = λ i x y → trans (P-cong pr (suc i) (P-∙ pr zero x y)) (P-∙ pr (suc i) _ _)
      ; into = λ i x → pres-A pr (suc i) zero (into pr zero x) , into pr (suc i) (P₀ x)
      ; fix = λ i (a₀ , aᵢ) → trans (P-cong pr (suc i) (fix pr zero a₀)) (fix pr (suc i) aᵢ)
      ; pres-X = λ i (x∈ , a₀) → pres-X pr (suc i) (pres-X pr zero x∈) , pres-A pr (suc i) zero (into pr zero _)
      ; pres-A = λ i j (a₀ , aⱼ) → pres-A pr (suc i) zero (into pr zero _) ,
                                   pres-A pr (suc i) (suc j) (pres-A pr zero (suc j) aⱼ) }
    del : Proj X (λ i → As (suc i))
    del = record
      { P = λ i → P pr (suc i)
      ; P-cong = λ i → P-cong pr (suc i)
      ; P-ε = λ i → P-ε pr (suc i)
      ; P-∙ = λ i → P-∙ pr (suc i)
      ; into = λ i → into pr (suc i)
      ; fix = λ i → fix pr (suc i)
      ; pres-X = λ i → pres-X pr (suc i)
      ; pres-A = λ i j → pres-A pr (suc i) (suc j) }
