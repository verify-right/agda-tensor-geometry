{-# OPTIONS --safe --without-K #-}
-- Relations with witnesses form a category with a tensor product.
--
-- Equality of relations is an isomorphism of witness types at each pair of points. Sequential composition gives
-- the category; parallel composition on pairs of points gives the tensor product, and `Relation.Witness.interchange`
-- is its composition law. The general theorems of `Shape.Tensor` then give, for all R and S:
--   split      R ⊗ S ≅ (R ⊗ Id) ⨾ (Id ⊗ S)
--   exchange   (R ⊗ Id) ⨾ (Id ⊗ S) ≅ (Id ⊗ S) ⨾ (R ⊗ Id)
-- Reference: S. Mac Lane, Categories for the Working Mathematician, 2nd ed., 1998, sections I.7 (the category Rel)
-- and VII.1 (monoidal categories).
module Relation.WitnessCategory where

open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Unit.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Witness hiding (Id)
import Shape.Category as Category
import Shape.Joint as Joint
import Shape.Tensor as Tensor

open _≅_

infix 4 _≃_
_≃_ : ∀ {A B} → Rel A B → Rel A B → Set
R ≃ S = ∀ x y → R x y ≅ S x y

Id : ∀ {A} → Rel A A
Id x y = x ≡ y

private
  ×-cong : ∀ {X X′ Y Y′} → X ≅ X′ → Y ≅ Y′ → (X × Y) ≅ (X′ × Y′)
  ×-cong p q = record
    { to      = λ (x , y) → to p x , to q y
    ; from    = λ (x , y) → from p x , from q y
    ; to∘from = λ (x , y) → cong₂ _,_ (to∘from p x) (to∘from q y)
    ; from∘to = λ (x , y) → cong₂ _,_ (from∘to p x) (from∘to q y) }

  Σ-cong : ∀ {B : Set} {X Y : B → Set} → (∀ b → X b ≅ Y b) → Σ B X ≅ Σ B Y
  Σ-cong p = record
    { to      = λ (b , x) → b , to (p b) x
    ; from    = λ (b , y) → b , from (p b) y
    ; to∘from = λ (b , y) → cong (b ,_) (to∘from (p b) y)
    ; from∘to = λ (b , x) → cong (b ,_) (from∘to (p b) x) }

  tt≡tt : (p : tt ≡ tt) → refl ≡ p
  tt≡tt = Decidable⇒UIP.≡-irrelevant _≟_ refl

category : Category.IsCategory {Hom = Rel} _≃_ Id _⨾_
category = record
  { isEquivalence = record
    { refl  = λ x y → record { to = λ r → r ; from = λ r → r ; to∘from = λ _ → refl ; from∘to = λ _ → refl }
    ; sym   = λ p x y → record { to = from (p x y) ; from = to (p x y) ; to∘from = from∘to (p x y) ; from∘to = to∘from (p x y) }
    ; trans = λ p q x y → record
      { to      = λ r → to (q x y) (to (p x y) r)
      ; from    = λ t → from (p x y) (from (q x y) t)
      ; to∘from = λ t → trans (cong (to (q x y)) (to∘from (p x y) _)) (to∘from (q x y) t)
      ; from∘to = λ r → trans (cong (from (p x y)) (from∘to (q x y) _)) (from∘to (p x y) r) } }
  ; ⨾-cong      = λ p q x z → Σ-cong λ y → ×-cong (p x y) (q y z)
  ; ⨾-identityˡ = ⨾-unitˡ
  ; ⨾-identityʳ = ⨾-unitʳ
  ; ⨾-assoc     = ⨾-assoc
  }

tensor : Tensor.IsTensor {Hom = Rel} {_⊗₀_ = _×_} {unit = ⊤} _≃_ Id _⨾_ _⊗_
  (λ R x y → R (tt , x) (tt , y)) (λ { R (x , y , z) (x′ , y′ , z′) → R ((x , y) , z) ((x′ , y′) , z′) })
tensor = record
  { ⊗-cong  = λ p q (x , y) (x′ , y′) → ×-cong (p x x′) (q y y′)
  ; ⊗-id    = λ (x , y) (x′ , y′) → record
    { to      = λ (p , q) → cong₂ _,_ p q
    ; from    = λ p → cong proj₁ p , cong proj₂ p
    ; to∘from = λ { refl → refl }
    ; from∘to = λ { (refl , refl) → refl } }
  ; ⊗-⨾     = interchange
  ; ρ-cong  = λ p x y → p (tt , x) (tt , y)
  ; α-cong  = λ { p (x , y , z) (x′ , y′ , z′) → p ((x , y) , z) ((x′ , y′) , z′) }
  ; ⊗-unit  = λ R x y → record
    { to = proj₂ ; from = refl ,_ ; to∘from = λ _ → refl ; from∘to = λ (p , r) → cong (_, r) (tt≡tt p) }
  ; ⊗-assoc = λ { R S T (x , y , z) (x′ , y′ , z′) → record
    { to = λ ((r , s) , t) → r , s , t ; from = λ (r , s , t) → (r , s) , t ; to∘from = λ _ → refl ; from∘to = λ _ → refl } }
  }

split : ∀ {A B C D} (R : Rel A B) (S : Rel C D) → R ⊗ S ≃ (R ⊗ Id) ⨾ (Id ⊗ S)
split = Tensor.split category tensor

exchange : ∀ {A B C D} (R : Rel A B) (S : Rel C D) → (R ⊗ Id) ⨾ (Id ⊗ S) ≃ (Id ⊗ S) ⨾ (R ⊗ Id)
exchange = Tensor.exchange category tensor

-- Composition on the left and on the right are commuting maps.
hom-joint : Joint.IsJoint {F = Rel} _≃_ Id (λ p q → q ⨾ p) Id _⨾_ (λ p x → p ⨾ x) (λ q x → x ⨾ q)
hom-joint = Joint.hom-joint category
