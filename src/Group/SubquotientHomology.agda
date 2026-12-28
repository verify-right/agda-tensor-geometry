{-# OPTIONS --safe --without-K #-}
-- Homology ker g / im f of two homomorphisms A –f→ B –g→ C of abelian groups.
--
-- An element is a cycle x with g x = 0; two cycles are equal when they differ by some f r. The construction does
-- not use g ∘ f = 0. When that holds, im f ⊆ ker g and this is the homology of the complex at B.
--
--   `homology`      the group;
--   `homology-iso`  a chain map (φ₁, φ₂, φ₃) with φ₁ surjective, φ₂ bijective and φ₃ injective induces an isomorphism.
--
-- Reference: C. Weibel, An Introduction to Homological Algebra, §1.1.
module Group.SubquotientHomology where

open import Level using (Level; _⊔_)
open import Algebra.Bundles using (AbelianGroup; Group)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Group.Torsion using (Iso)
import Group.ImageQuotient

private
  variable a b c α β γ : Level

Hom : AbelianGroup a α → AbelianGroup b β → Set _
Hom A B = GroupHomomorphism (AbelianGroup.rawGroup A) (AbelianGroup.rawGroup B)

module _ (A : AbelianGroup a α) (B : AbelianGroup b β) (C : AbelianGroup c γ) (f : Hom A B) (g : Hom B C) where
  private
    module B = AbelianGroup B
    module C = AbelianGroup C
    module g = GroupHomomorphism g
    module Q = Group.ImageQuotient (AbelianGroup.group A) B f
    module G = Group Q.quotient

  Cycle : B.Carrier → Set γ
  Cycle x = g.⟦ x ⟧ C.≈ C.ε

  homology : AbelianGroup (b ⊔ γ) (a ⊔ β)
  homology = record
    { Carrier = ∃ Cycle
    ; _≈_ = λ x y → proj₁ x Q.∼ proj₁ y
    ; _∙_ = λ x y → proj₁ x B.∙ proj₁ y ,
        C.trans (g.homo (proj₁ x) (proj₁ y)) (C.trans (C.∙-cong (proj₂ x) (proj₂ y)) (C.identityˡ C.ε))
    ; ε = B.ε , g.ε-homo
    ; _⁻¹ = λ x → proj₁ x B.⁻¹ ,
        C.trans (g.⁻¹-homo (proj₁ x)) (C.trans (C.⁻¹-cong (proj₂ x)) ε⁻¹≈ε)
    ; isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = G.refl ; sym = G.sym ; trans = G.trans }
              ; ∙-cong = G.∙-cong }
            ; assoc = λ x y z → G.assoc (proj₁ x) (proj₁ y) (proj₁ z) }
          ; identity = (λ x → G.identityˡ (proj₁ x)) , (λ x → G.identityʳ (proj₁ x)) }
        ; inverse = (λ x → G.inverseˡ (proj₁ x)) , (λ x → G.inverseʳ (proj₁ x))
        ; ⁻¹-cong = G.⁻¹-cong }
      ; comm = λ x y → Q.embed (B.comm (proj₁ x) (proj₁ y)) }
    }
    where open import Algebra.Properties.AbelianGroup C using (ε⁻¹≈ε)

module _ {a b c a′ b′ c′ α β γ α′ β′ γ′}
  {A : AbelianGroup a α} {B : AbelianGroup b β} {C : AbelianGroup c γ}
  {A′ : AbelianGroup a′ α′} {B′ : AbelianGroup b′ β′} {C′ : AbelianGroup c′ γ′}
  (f : Hom A B) (g : Hom B C) (f′ : Hom A′ B′) (g′ : Hom B′ C′)
  (φ₁ : Iso A A′) (φ₂ : Iso B B′) (φ₃ : Iso C C′) where
  private
    module B = AbelianGroup B
    module C = AbelianGroup C
    module B′ = AbelianGroup B′
    module C′ = AbelianGroup C′
    module f = GroupHomomorphism f
    module g = GroupHomomorphism g
    module f′ = GroupHomomorphism f′
    module g′ = GroupHomomorphism g′
    module φ₁ = Iso φ₁
    module φ₂ = Iso φ₂
    module φ₃ = Iso φ₃

  homology-iso : (∀ x → φ₂.⟦ f.⟦ x ⟧ ⟧ B′.≈ f′.⟦ φ₁.⟦ x ⟧ ⟧) → (∀ x → φ₃.⟦ g.⟦ x ⟧ ⟧ C′.≈ g′.⟦ φ₂.⟦ x ⟧ ⟧) →
    Iso (homology A B C f g) (homology A′ B′ C′ f′ g′)
  homology-iso left right = record
    { hom = record
      { ⟦_⟧ = map
      ; isGroupHomomorphism = record
        { isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = λ {x} {y} → forward (proj₁ x) (proj₁ y) }
            ; homo = λ x y → Q′.embed (φ₂.homo (proj₁ x) (proj₁ y)) }
          ; ε-homo = Q′.embed φ₂.ε-homo }
        ; ⁻¹-homo = λ x → Q′.embed (GroupHomomorphism.⁻¹-homo φ₂.hom (proj₁ x)) } }
    ; reflect = λ {x} {y} → backward (proj₁ x) (proj₁ y)
    ; onto = λ y → let x , e = φ₂.onto (proj₁ y) in
        (x , φ₃.reflect (C′.trans (right x) (C′.trans (g′.⟦⟧-cong (B′.sym e)) (C′.trans (proj₂ y) (C′.sym φ₃.ε-homo))))) ,
        Q′.embed e
    }
    where
    module Q = Group.ImageQuotient (AbelianGroup.group A) B f
    module Q′ = Group.ImageQuotient (AbelianGroup.group A′) B′ f′

    map : ∃ (Cycle A B C f g) → ∃ (Cycle A′ B′ C′ f′ g′)
    map (x , e) = φ₂.⟦ x ⟧ , C′.trans (C′.sym (right x)) (C′.trans (φ₃.⟦⟧-cong e) φ₃.ε-homo)

    forward : ∀ x y → x Q.∼ y → φ₂.⟦ x ⟧ Q′.∼ φ₂.⟦ y ⟧
    forward x y (r , e) = φ₁.⟦ r ⟧ ,
      B′.trans (φ₂.⟦⟧-cong e) (B′.trans (φ₂.homo f.⟦ r ⟧ y) (B′.∙-congʳ (left r)))

    backward : ∀ x y → φ₂.⟦ x ⟧ Q′.∼ φ₂.⟦ y ⟧ → x Q.∼ y
    backward x y (s , e) = let r , p = φ₁.onto s in r , φ₂.reflect
      (B′.trans e (B′.trans (B′.∙-congʳ (B′.trans (f′.⟦⟧-cong p) (B′.sym (left r)))) (B′.sym (φ₂.homo f.⟦ r ⟧ y))))
