{-# OPTIONS --safe --without-K #-}
-- For R → S → T, write I for the first image and B for the second map.
-- The two quotient sequences share B(S)/B(I).
open import Algebra.Bundles using (Group; AbelianGroup)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
module Group.IndexSequence {r s t ρ σ τ} (R : Group r ρ)
  (S : AbelianGroup s σ) (T : AbelianGroup t τ)
  (A : GroupHomomorphism (Group.rawGroup R) (AbelianGroup.rawGroup S))
  (B : GroupHomomorphism (AbelianGroup.rawGroup S) (AbelianGroup.rawGroup T)) where

open import Data.Product.Base using (∃; Σ; _,_; proj₁)
open import Agda.Primitive using (_⊔_)
open import Algebra.Morphism.Construct.Composition using (groupHomomorphism)
open import Group.ExactIndex using (Extension)
import Group.ImageQuotient
private
  module S = AbelianGroup S
  module T = AbelianGroup T
  module A = GroupHomomorphism A
  module B = GroupHomomorphism B
  a = A.⟦_⟧
  b = B.⟦_⟧
  BA = groupHomomorphism {M₁ = R} {M₂ = S.group} {M₃ = T.group} A B

module Source = Group.ImageQuotient R S A
module Target = Group.ImageQuotient R T BA
module Outer = Group.ImageQuotient S.group T B

-- Retain membership evidence but compare only the underlying elements.
private
  module Sub {c ℓ p} (G : Group c ℓ) (P : Group.Carrier G → Set p)
    (unit : P (Group.ε G))
    (mul : ∀ {x y} → P x → P y → P (Group._∙_ G x y))
    (inv : ∀ {x} → P x → P (Group._⁻¹ G x)) where
    open Group G
    subgroup : Group (c ⊔ p) ℓ
    subgroup = record
      { Carrier = Σ Carrier P
      ; _≈_ = λ x y → proj₁ x ≈ proj₁ y
      ; _∙_ = λ { (x , u) (y , v) → x ∙ y , mul u v }
      ; ε = ε , unit
      ; _⁻¹ = λ { (x , u) → (x ⁻¹) , inv u }
      ; isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = refl ; sym = sym ; trans = trans }
              ; ∙-cong = ∙-cong }
            ; assoc = λ x y z → assoc (proj₁ x) (proj₁ y) (proj₁ z) }
          ; identity = (λ x → identityˡ (proj₁ x)) , (λ x → identityʳ (proj₁ x)) }
        ; inverse = (λ x → inverseˡ (proj₁ x)) , (λ x → inverseʳ (proj₁ x))
        ; ⁻¹-cong = ⁻¹-cong }
      }

  open import Algebra.Properties.Group T.group using () renaming (ε⁻¹≈ε to ε-inverse)
  module K = Sub Source.quotient (λ x → b x T.≈ T.ε) B.ε-homo
    (λ {x} {y} u v → T.trans (B.homo x y) (T.trans (T.∙-cong u v) (T.identityˡ T.ε)))
    (λ {x} u → T.trans (B.⁻¹-homo x) (T.trans (T.⁻¹-cong u) ε-inverse))

  module H = Sub Target.quotient (λ y → ∃ λ x → y T.≈ b x)
    (S.ε , T.sym B.ε-homo)
    (λ { (x , u) (y , v) → x S.∙ y , T.trans (T.∙-cong u v) (T.sym (B.homo x y)) })
    (λ { (x , u) → (x S.⁻¹) , T.trans (T.⁻¹-cong u) (T.sym (B.⁻¹-homo x)) })

Kernel = K.subgroup
Intermediate = H.subgroup

private
  module Q = Group Source.quotient
  module L = Group Target.quotient
  module O = Group Outer.quotient
  module M = Group Intermediate

  map : GroupHomomorphism Q.rawGroup M.rawGroup
  map = record
    { ⟦_⟧ = λ x → b x , x , T.refl
    ; isGroupHomomorphism = record
      { isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = respects }
          ; homo = λ x y → Target.embed (B.homo x y) }
        ; ε-homo = Target.embed B.ε-homo }
      ; ⁻¹-homo = λ x → Target.embed (B.⁻¹-homo x) }
    }
    where
    respects : ∀ {x y} → x Q.≈ y → b x L.≈ b y
    respects {y = y} (z , e) = z , T.trans (B.⟦⟧-cong e) (B.homo (a z) y)

  forget : GroupHomomorphism L.rawGroup O.rawGroup
  forget = record
    { ⟦_⟧ = λ y → y
    ; isGroupHomomorphism = record
      { isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ { (z , e) → a z , e } }
          ; homo = λ _ _ → O.refl }
        ; ε-homo = O.refl }
      ; ⁻¹-homo = λ _ → O.refl }
    }

-- If Bx = B(Az), subtract Az to obtain a kernel representative of x + I.
source-sequence : Extension Kernel Source.quotient Intermediate
source-sequence = record
  { ι = proj₁
  ; π = map
  ; preserve = λ e → e
  ; reflect = λ e → e
  ; zero = λ { (x , e) → Target.embed e }
  ; exact = lift
  ; onto = λ { (y , x , e) → x , Target.embed (T.sym e) }
  }
  where
  open import Algebra.Properties.Group S.group using (\\-leftDividesˡ)
  lift : ∀ x → b x L.≈ T.ε → ∃ λ (y : Group.Carrier Kernel) → x Q.≈ proj₁ y
  lift x e = let z , d = Target.class-zero e in
    (S._⁻¹ (a z) S.∙ x , ker z d) , z , S.sym (\\-leftDividesˡ (a z) x)
    where
    ker : ∀ z → b x T.≈ b (a z) → b (S._⁻¹ (a z) S.∙ x) T.≈ T.ε
    ker z d = T.trans (B.homo (S._⁻¹ (a z)) x)
      (T.trans (T.∙-cong (B.⁻¹-homo (a z)) d) (T.inverseˡ (b (a z))))

target-sequence : Extension Intermediate Target.quotient Outer.quotient
target-sequence = record
  { ι = proj₁
  ; π = forget
  ; preserve = λ e → e
  ; reflect = λ e → e
  ; zero = λ { (y , x , e) → O.trans (Outer.embed e) (Outer.vanish x) }
  ; exact = λ y e → (y , Outer.class-zero e) , L.refl
  ; onto = λ y → y , O.refl
  }
