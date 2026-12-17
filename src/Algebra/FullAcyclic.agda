{-# OPTIONS --safe --without-K #-}
-- Acyclicity in all degrees, including degree 0, for a distributive spanning arrangement.
--
-- `full-acyclic`: if `Dist X As` holds and every x ∈ X is a sum Σ aᵢ with aᵢ ∈ X ∩ Aᵢ (`Spanning`, i.e. X = Σ Aᵢ
-- with witnesses), then every arrangement cycle is a boundary (`Algebra.ConeTransfer.Acyclic`).
-- Proof: write the degree-0 value as Σ aᵢ; the singleton chain s = singletons a has ∂s = Σ a at ∅ and ε elsewhere
-- (`∂-singletons`). Then f − ∂s is a cycle vanishing at ∅, so f − ∂s = ∂b′ (`DistributiveAcyclic.acyclic`)
-- and f = ∂(b′ + s).
open import Algebra.Bundles using (AbelianGroup)
module Algebra.FullAcyclic {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (ε⁻¹≈ε)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (In; Dist; Cycle; acyclic; ∂-singletons)
open import Algebra.ConeTransfer G using (Chain-in; Acyclic)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
import Relation.Binary.PropositionalEquality as P

module _ {p : Level} where
  Spanning : ∀ {n} → Subgroup p → (Fin n → Subgroup p) → Set (c ⊔ ℓ ⊔ p)
  Spanning {n} X As = ∀ x → member X x →
    Σ[ a ∈ (Fin n → A) ] ((∀ i → member X (a i) × member (As i) (a i)) × x ≈ Σ a)

  private
    singletons-X : ∀ {n} (X : Subgroup p) (a : Fin n → A) → (∀ i → member X (a i)) → ∀ U → member X (singletons a U)
    singletons-X {zero} X a m U = ε-closed X
    singletons-X {suc n} X a m (true ∷ V) with isNone V
    ... | true = m zero
    ... | false = ε-closed X
    singletons-X {suc n} X a m (false ∷ V) = singletons-X X (λ i → a (suc i)) (λ i → m (suc i)) V

    if-cases : ∀ {q} (P : A → Set q) b {x y} → P x → P y → P (if b then x else y)
    if-cases P true px py = px
    if-cases P false px py = py

  full-acyclic : ∀ {n} (X : Subgroup p) (As : Fin n → Subgroup p) → Dist X As → Spanning X As → Acyclic X As
  full-acyclic {n} X As dist span f f-in f-cyc = b , b-in , b-∂
    where
    sp = span (f none) (proj₁ (f-in none))
    a = proj₁ sp
    s = singletons a
    s-in : Chain-in X As s
    s-in U = singletons-X X a (λ i → proj₁ (proj₁ (proj₂ sp) i)) U ,
             singletons-within As a (λ i → proj₂ (proj₁ (proj₂ sp) i)) U
    ds-in : Chain-in X As (∂ s)
    ds-in V = closed X s (λ U → proj₁ (s-in U)) V , supported As s (λ U → proj₂ (s-in U)) V
    f′ : Chain n
    f′ V = f V ∙ ∂ s V ⁻¹
    f′-in : Chain-in X As f′
    f′-in V = ∙-closed X (proj₁ (f-in V)) (⁻¹-closed X (proj₁ (ds-in V))) ,
              λ i e → ∙-closed (As i) (proj₂ (f-in V) i e) (⁻¹-closed (As i) (proj₂ (ds-in V) i e))
    f′-cyc : Cycle f′
    f′-cyc V = trans (∂-add f (λ W → ∂ s W ⁻¹) V)
      (trans (∙-cong (f-cyc V) (trans (∂-inverse (∂ s) V) (trans (⁻¹-cong (square-zero s V)) ε⁻¹≈ε))) (identityˡ ε))
    f′∅ : f′ none ≈ ε
    f′∅ = trans (∙-cong (proj₂ (proj₂ sp)) (⁻¹-cong (trans (∂-singletons a (none {n})) if-none-Σ))) (inverseʳ (Σ a))
      where
      if-none-Σ : (if isNone (none {n}) then Σ a else ε) ≈ Σ a
      if-none-Σ = P.subst (λ t → (if t then Σ a else ε) ≈ Σ a) (P.sym (isNone-none n)) refl
    sol = acyclic X As dist f′ f′-in f′-cyc f′∅
    b′ = proj₁ sol
    b : Chain n
    b V = b′ V ∙ s V
    b-in : Chain-in X As b
    b-in V = ∙-closed X (proj₁ (proj₁ (proj₂ sol) V)) (proj₁ (s-in V)) ,
             λ i e → ∙-closed (As i) (proj₂ (proj₁ (proj₂ sol) V) i e) (proj₂ (s-in V) i e)
    b-∂ : ∂ b ≋ f
    b-∂ V = trans (∂-add b′ s V) (trans (∙-congʳ (proj₂ (proj₂ sol) V))
      (trans (assoc _ _ _) (trans (∙-congˡ (inverseˡ (∂ s V))) (identityʳ (f V)))))
