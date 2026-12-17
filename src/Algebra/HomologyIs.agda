{-# OPTIONS --safe --without-K #-}
-- "The homology of an arrangement is Z", stated constructively by a class map λ from chains to Z:
-- an arrangement cycle is a boundary exactly when λ of it is 0, and every z ∈ Z is λ of a cycle.
--
-- `step`: if the deletion part is acyclic (`Algebra.ConeTransfer.Acyclic`) and the restriction has homology Z
-- via λ′, then the full arrangement has homology Z via f ↦ λ′(f(0 ∪ −)).
-- `zero-base`: if every Aᵢ is the zero subgroup (n ≥ 1), the cycles are the chains concentrated at ∅ and the
-- boundaries are 0, so the value at ∅ is a class map onto X.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.HomologyIs {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (ε⁻¹≈ε)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (_∩_; In; Cycle; clear; ∂-clear)
open import Algebra.ConeTransfer G using (Chain-in; Acyclic; module Split)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
import Relation.Binary.PropositionalEquality as P
import Data.Empty
open import Relation.Binary.Bundles using (Setoid)

module _ {p z ℓz : Level} where
  record HomologyIs {n} (X : Subgroup p) (As : Fin n → Subgroup p) (Z : Setoid z ℓz) (0Z : Setoid.Carrier Z)
      : Set (c ⊔ ℓ ⊔ p ⊔ z ⊔ ℓz) where
    open Setoid Z using () renaming (_≈_ to _≈Z_)
    field
      λ′ : Chain n → Setoid.Carrier Z
      λ-cong : ∀ {f g} → f ≋ g → λ′ f ≈Z λ′ g
      bd→0 : ∀ f → Chain-in X As f → Cycle f → ∀ b → Chain-in X As b → ∂ b ≋ f → λ′ f ≈Z 0Z
      0→bd : ∀ f → Chain-in X As f → Cycle f → λ′ f ≈Z 0Z → Σ[ b ∈ Chain n ] (Chain-in X As b × ∂ b ≋ f)
      onto : ∀ (x : Setoid.Carrier Z) → Σ[ f ∈ Chain n ] (Chain-in X As f × Cycle f × λ′ f ≈Z x)

  module _ {n} (X : Subgroup p) (As : Fin (suc n) → Subgroup p) (Z : Setoid z ℓz) (0Z : Setoid.Carrier Z) where
    open Split X As

    step : Acyclic X Rest → HomologyIs X′ Res Z 0Z → HomologyIs X As Z 0Z
    step acyc h = record
      { λ′ = λ f → H.λ′ (λ V → f (true ∷ V))
      ; λ-cong = λ e → H.λ-cong (λ V → e (true ∷ V))
      ; bd→0 = λ f f-in f-cyc b b-in b-∂ →
          let r = to-res f b b-in b-∂ in
          H.bd→0 (ft f) (ft-in f f-in) (ft-cyc f f-cyc) (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
      ; 0→bd = λ f f-in f-cyc z →
          let r = H.0→bd (ft f) (ft-in f f-in) (ft-cyc f f-cyc) z in
          to-full acyc f f-in f-cyc (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
      ; onto = λ x →
          let o = H.onto x ; l = lift acyc (proj₁ o) (proj₁ (proj₂ o)) (proj₁ (proj₂ (proj₂ o))) in
          proj₁ l , proj₁ (proj₂ l) , proj₁ (proj₂ (proj₂ l)) ,
          Setoid.trans Z (H.λ-cong (proj₂ (proj₂ (proj₂ l)))) (proj₂ (proj₂ (proj₂ o))) }
      where
      module H = HomologyIs h
      ft : Chain (suc n) → Chain n
      ft f V = f (true ∷ V)
      ft-in : ∀ f → Chain-in X As f → Chain-in X′ Res (ft f)
      ft-in f m V = (proj₁ (m (true ∷ V)) , proj₂ (m (true ∷ V)) zero P.refl) ,
                    λ i e → proj₂ (m (true ∷ V)) zero P.refl , proj₂ (m (true ∷ V)) (suc i) e
      ft-cyc : ∀ f → Cycle f → Cycle (ft f)
      ft-cyc f cyc V = trans (sym (⁻¹-involutive _)) (trans (⁻¹-cong (cyc (true ∷ V))) ε⁻¹≈ε)
        where open import Algebra.Properties.Group group using (⁻¹-involutive)

module _ {p : Level} where
  private
    some-true : ∀ {m} (U : Vec Bool m) → isNone U P.≡ false → Σ[ i ∈ Fin m ] (lookup U i P.≡ true)
    some-true (true ∷ U) _ = zero , P.refl
    some-true (false ∷ U) e = let r = some-true U e in suc (proj₁ r) , proj₂ r

    Σ-ε : ∀ {m} (b : Fin m → A) → (∀ i → b i ≈ ε) → Σ b ≈ ε
    Σ-ε {zero} b z = refl
    Σ-ε {suc m} b z = trans (∙-cong (z zero) (Σ-ε (λ i → b (suc i)) (λ i → z (suc i)))) (identityˡ ε)

    none-unique : ∀ {m} (U : Vec Bool m) → isNone U P.≡ true → U P.≡ none
    none-unique [] _ = P.refl
    none-unique (false ∷ U) e = P.cong (false ∷_) (none-unique U e)

    if-true′ : ∀ {b} {x y : A} → b P.≡ true → (if b then x else y) ≈ x
    if-true′ P.refl = refl

    single-in : ∀ {m} (i : Fin m) → lookup (single i) i P.≡ true
    single-in zero = P.refl
    single-in (suc i) = single-in i

  zero-base : ∀ {m} (X : Subgroup p) (As : Fin (suc m) → Subgroup p) →
    (∀ x → member X x) → (∀ i {x} → member (As i) x → x ≈ ε) → HomologyIs {p} {c} {ℓ} X As setoid ε
  zero-base {m} X As all-X zero-A = record
    { λ′ = λ f → f none
    ; λ-cong = λ e → e none
    ; bd→0 = λ f _ _ b b-in b-∂ → trans (sym (b-∂ none)) (trans (bottom b)
               (Σ-ε (λ i → b (single i)) (λ i → zero-A i (proj₂ (b-in (single i)) i (single-in i)))))
    ; 0→bd = λ f f-in _ z → (λ _ → ε) , (λ U → ε-closed X , λ i _ → ε-closed (As i)) , λ U → trans (∂-zero U) (sym (vanish f f-in z U))
    ; onto = λ x → δ x , δ-in x , δ-cyc x , if-true′ (isNone-none (suc m)) }
    where
    vanish : ∀ f → Chain-in X As f → f none ≈ ε → ∀ U → f U ≈ ε
    vanish f f-in z U with isNone U in eq
    ... | true = P.subst (λ V → f V ≈ ε) (P.sym (none-unique U eq)) z
    ... | false = let r = some-true U eq in zero-A (proj₁ r) (proj₂ (f-in U) (proj₁ r) (proj₂ r))
    δ : A → Chain (suc m)
    δ x U = if isNone U then x else ε
    δ-in : ∀ x → Chain-in X As (δ x)
    δ-in x U with isNone U in eq
    ... | true = all-X x , λ i e → Data.Empty.⊥-elim (none-lookup U i eq e)
    ... | false = ε-closed X , λ i _ → ε-closed (As i)
    δ-cyc : ∀ x → Cycle (δ x)
    δ-cyc x V = trans (sym (∂-clear (δ x) V)) (trans (∂-cong k V) (∂-zero V))
      where
      k : clear (δ x) ≋ (λ _ → ε)
      k U with isNone U
      ... | true = refl
      ... | false = refl
