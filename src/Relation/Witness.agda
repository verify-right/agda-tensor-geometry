{-# OPTIONS --safe --without-K #-}
-- Witness-bearing composition of relations.
--
-- A relation is a family of witness types R x y. Sequential composition collects the intermediate
-- point: (R ⨾ S) x z = Σ y. R x y × S y z. Parallel composition acts on pairs: (R ⊗ S) (x₁,x₂) (y₁,y₂) =
-- R x₁ y₁ × S x₂ y₂. The laws below are isomorphisms of witness types (not merely logical equivalences):
--   associativity of ⨾, unit laws for the equality relation, and the interchange law
--   (R ⊗ S) ⨾ (R′ ⊗ S′) ≅ (R ⨾ R′) ⊗ (S ⨾ S′).
-- They are reassociations of dependent sums. Extensional feasibility (∃ instead of Σ) and counting
-- semantics (`Presentation.Fibre`, `Relation.Multiplicity`) are separate interpretations.
module Relation.Witness where

open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

Rel : Set → Set → Set₁
Rel A B = A → B → Set

record _≅_ (X Y : Set) : Set where
  field
    to   : X → Y
    from : Y → X
    to∘from : ∀ y → to (from y) ≡ y
    from∘to : ∀ x → from (to x) ≡ x

module _ {A B C : Set} where
  infixl 5 _⨾_
  _⨾_ : Rel A B → Rel B C → Rel A C
  (R ⨾ S) x z = Σ B λ y → R x y × S y z

module _ {A B C D : Set} (R : Rel A B) (S : Rel B C) (T : Rel C D) where
  ⨾-assoc : ∀ x w → ((R ⨾ S) ⨾ T) x w ≅ (R ⨾ (S ⨾ T)) x w
  ⨾-assoc x w = record
    { to = λ { (z , (y , r , s) , t) → y , r , z , s , t }
    ; from = λ { (y , r , z , s , t) → z , (y , r , s) , t }
    ; to∘from = λ _ → refl
    ; from∘to = λ _ → refl }

module _ {A B : Set} (R : Rel A B) where
  Id : ∀ {A} → Rel A A
  Id x y = x ≡ y

  ⨾-unitˡ : ∀ x y → (Id ⨾ R) x y ≅ R x y
  ⨾-unitˡ x y = record
    { to = λ { (.x , refl , r) → r }
    ; from = λ r → x , refl , r
    ; to∘from = λ _ → refl
    ; from∘to = λ { (.x , refl , r) → refl } }

  ⨾-unitʳ : ∀ x y → (R ⨾ Id) x y ≅ R x y
  ⨾-unitʳ x y = record
    { to = λ { (.y , r , refl) → r }
    ; from = λ r → y , r , refl
    ; to∘from = λ _ → refl
    ; from∘to = λ { (.y , r , refl) → refl } }

-- Parallel composition.
module _ {A₁ A₂ B₁ B₂ : Set} where
  infixr 6 _⊗_
  _⊗_ : Rel A₁ B₁ → Rel A₂ B₂ → Rel (A₁ × A₂) (B₁ × B₂)
  (R ⊗ S) (x₁ , x₂) (y₁ , y₂) = R x₁ y₁ × S x₂ y₂

module _ {A₁ A₂ B₁ B₂ C₁ C₂ : Set}
         (R : Rel A₁ B₁) (S : Rel A₂ B₂) (R′ : Rel B₁ C₁) (S′ : Rel B₂ C₂) where
  interchange : ∀ x z → ((R ⊗ S) ⨾ (R′ ⊗ S′)) x z ≅ ((R ⨾ R′) ⊗ (S ⨾ S′)) x z
  interchange (x₁ , x₂) (z₁ , z₂) = record
    { to = λ { ((y₁ , y₂) , (r , s) , (r′ , s′)) → (y₁ , r , r′) , (y₂ , s , s′) }
    ; from = λ { ((y₁ , r , r′) , (y₂ , s , s′)) → (y₁ , y₂) , (r , s) , (r′ , s′) }
    ; to∘from = λ _ → refl
    ; from∘to = λ _ → refl }
