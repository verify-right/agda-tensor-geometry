{-# OPTIONS --safe --without-K #-}
-- Subgroup code-cut: a subgroup C ≤ A × B of finite abelian groups is a difunctional relation, and its
-- classes are cosets of K_A × K_B.
--
-- C is given by a Boolean table on Fin a × Fin b (the groups are on Fin a, Fin b) that contains (0,0) and is
-- closed under subtraction. Then
--   (a,b), (a′,b), (a′,b′) ∈ C  ⇒  (a,b′) ∈ C       via  (a,b) − (a′,b) + (a′,b′),
-- so `Relation.Difunctional.classes` applies. For the class k with representatives (uₖ, vₖ) ∈ C:
--   π x = k   ⇔  (x − uₖ, 0) ∈ C        (left fibre = uₖ + K_A),
--   ρ y = k   ⇔  (0, y − vₖ) ∈ C        (right fibre = vₖ + K_B).
-- No quotient group is constructed. Counting is in `Group.CodeCutCount`.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Algebra.Structures using (IsAbelianGroup)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; sym; trans; cong; cong₂; subst)
module Group.CodeCut {a b : ℕ}
  (_+ᴬ_ : Fin a → Fin a → Fin a) (-ᴬ_ : Fin a → Fin a) (0ᴬ : Fin a) (isA : IsAbelianGroup _≡_ _+ᴬ_ 0ᴬ -ᴬ_)
  (_+ᴮ_ : Fin b → Fin b → Fin b) (-ᴮ_ : Fin b → Fin b) (0ᴮ : Fin b) (isB : IsAbelianGroup _≡_ _+ᴮ_ 0ᴮ -ᴮ_)
  (C : Fin a → Fin b → Bool)
  (C0 : C 0ᴬ 0ᴮ ≡ true)
  (Csub : ∀ {x y x′ y′} → C x y ≡ true → C x′ y′ ≡ true → C (x +ᴬ (-ᴬ x′)) (y +ᴮ (-ᴮ y′)) ≡ true) where

open import Relation.Difunctional using (Difunctional; Classes; classes)
open import Algebra.Bundles using (AbelianGroup)
import Algebra.Properties.Group as GroupP

private
  GA : AbelianGroup _ _
  GA = record { Carrier = Fin a ; _≈_ = _≡_ ; _∙_ = _+ᴬ_ ; ε = 0ᴬ ; _⁻¹ = -ᴬ_ ; isAbelianGroup = isA }
  GB : AbelianGroup _ _
  GB = record { Carrier = Fin b ; _≈_ = _≡_ ; _∙_ = _+ᴮ_ ; ε = 0ᴮ ; _⁻¹ = -ᴮ_ ; isAbelianGroup = isB }
  module A = AbelianGroup GA
  module B = AbelianGroup GB
  module PA = GroupP A.group
  module PB = GroupP B.group

-- Group identities used below, in additive notation.
sub-add-ᴬ : ∀ x y → ((x +ᴬ (-ᴬ y)) +ᴬ y) ≡ x
sub-add-ᴬ x y = trans (A.assoc x (-ᴬ y) y) (trans (cong (x +ᴬ_) (A.inverseˡ y)) (A.identityʳ x))

sub-add-ᴮ : ∀ x y → ((x +ᴮ (-ᴮ y)) +ᴮ y) ≡ x
sub-add-ᴮ x y = trans (B.assoc x (-ᴮ y) y) (trans (cong (x +ᴮ_) (B.inverseˡ y)) (B.identityʳ x))

-- Closure under negation and addition.
Cneg : ∀ {x y} → C x y ≡ true → C (-ᴬ x) (-ᴮ y) ≡ true
Cneg h = subst₂′ (Csub C0 h)
  where subst₂′ = λ p → subst (λ t → C t _ ≡ true) (A.identityˡ _) (subst (λ t → C _ t ≡ true) (B.identityˡ _) p)

Cadd : ∀ {x y x′ y′} → C x y ≡ true → C x′ y′ ≡ true → C (x +ᴬ x′) (y +ᴮ y′) ≡ true
Cadd h h′ = subst (λ t → C t _ ≡ true) (cong (_ +ᴬ_) (PA.⁻¹-involutive _))
  (subst (λ t → C _ t ≡ true) (cong (_ +ᴮ_) (PB.⁻¹-involutive _)) (Csub h (Cneg h′)))

-- Subgroups are difunctional.
difunctional : Difunctional C
difunctional {x} {x′} {y} {y′} h₁ h₂ h₃ =
  subst (λ t → C t _ ≡ true) (sub-add-ᴬ x x′)
    (subst (λ t → C _ t ≡ true) (trans (cong (_+ᴮ y′) (B.inverseʳ y)) (B.identityˡ y′)) (Cadd (Csub h₁ h₂) h₃))

------------------------------------------------------------------------
-- Classes are cosets.

-- Classes are opaque: any class structure for C works (`classes C difunctional` provides one).
module Fibres (cl : Classes C) where
  open Classes cl


  just-inj : ∀ {n} {k l : Fin n} → just k ≡ just l → k ≡ l
  just-inj refl = refl

  uv-in : ∀ k → C (u k) (v k) ≡ true
  uv-in k = ⇐iff (πu k) (ρv k)

  -- Left fibre of a class: π x = k ⇔ (x − uₖ, 0) ∈ C.
  left⇒ : ∀ {x k} → π x ≡ just k → C (x +ᴬ (-ᴬ u k)) 0ᴮ ≡ true
  left⇒ {x} {k} px = subst (λ t → C _ t ≡ true) (B.inverseʳ (v k)) (Csub (⇐iff px (ρv k)) (uv-in k))

  left⇐ : ∀ {x k} → C (x +ᴬ (-ᴬ u k)) 0ᴮ ≡ true → π x ≡ just k
  left⇐ {x} {k} h with iff⇒ (PE.subst₂ (λ s t → C s t ≡ true) (sub-add-ᴬ x (u k)) (B.identityˡ (v k)) (Cadd h (uv-in k)))
  ... | k′ , px , ry = subst (λ t → π x ≡ just t) (just-inj (trans (sym ry) (ρv k))) px

  -- Right fibre of a class: ρ y = k ⇔ (0, y − vₖ) ∈ C.
  right⇒ : ∀ {y k} → ρ y ≡ just k → C 0ᴬ (y +ᴮ (-ᴮ v k)) ≡ true
  right⇒ {y} {k} ry = subst (λ t → C t _ ≡ true) (A.inverseʳ (u k)) (Csub (⇐iff (πu k) ry) (uv-in k))

  right⇐ : ∀ {y k} → C 0ᴬ (y +ᴮ (-ᴮ v k)) ≡ true → ρ y ≡ just k
  right⇐ {y} {k} h with iff⇒ (fix (Cadd (uv-in k) h))
    where
    fix = λ p → subst (λ t → C t _ ≡ true) (A.identityʳ (u k))
            (subst (λ t → C _ t ≡ true) (trans (B.comm (v k) (y +ᴮ (-ᴮ v k))) (sub-add-ᴮ y (v k))) p)
  ... | k′ , px , ry = subst (λ t → ρ y ≡ just t) (just-inj (trans (sym px) (πu k))) ry

