{-# OPTIONS --safe --without-K #-}
-- The quotient G/D of an abelian group by a subgroup D, as the same carrier and operations with the coarser
-- equality x ≈_D y ⇔ x ∙ y⁻¹ ∈ D (`_/_`). `lift`: equal elements are congruent; a subgroup A ⊇ D of G
-- is a subgroup of G/D (`sub/`).
open import Algebra.Bundles using (AbelianGroup)
module Algebra.QuotientGroup {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.AbelianGroup G using (⁻¹-∙-comm)
open import Algebra.Properties.Group group using (⁻¹-involutive)
open import Algebra.DeletionComplex G using (Subgroup; member; ε-closed; ∙-closed; ⁻¹-closed; resp)
import Algebra.DeletionComplex as DC
open import Data.Product.Base using (_,_)
open import Level using (Level; _⊔_)

private
  telescope : ∀ x y z → (x ∙ y ⁻¹) ∙ (y ∙ z ⁻¹) ≈ x ∙ z ⁻¹
  telescope x y z = trans (assoc x (y ⁻¹) (y ∙ z ⁻¹))
    (∙-congˡ (trans (sym (assoc (y ⁻¹) y (z ⁻¹))) (trans (∙-congʳ (inverseˡ y)) (identityˡ (z ⁻¹)))))

  swap4 : ∀ a b x y → (a ∙ b) ∙ (x ∙ y) ≈ (a ∙ x) ∙ (b ∙ y)
  swap4 a b x y = trans (assoc a b (x ∙ y)) (trans (∙-congˡ (trans (sym (assoc b x y)) (trans (∙-congʳ (comm b x)) (assoc x b y))))
    (sym (assoc a x (b ∙ y))))

module _ {p : Level} (D : Subgroup p) where
  infix 4 _≈D_
  _≈D_ : A → A → Set p
  x ≈D y = member D (x ∙ y ⁻¹)

  lift : ∀ {x y} → x ≈ y → x ≈D y
  lift {x} {y} e = resp D (sym (trans (∙-congʳ e) (inverseʳ y))) (ε-closed D)

  private
    sym′ : ∀ {x y} → x ≈D y → y ≈D x
    sym′ {x} {y} d = resp D (trans (sym (⁻¹-∙-comm x (y ⁻¹))) (trans (∙-congˡ (⁻¹-involutive y)) (comm (x ⁻¹) y))) (⁻¹-closed D d)

    trans′ : ∀ {x y z} → x ≈D y → y ≈D z → x ≈D z
    trans′ {x} {y} {z} d e = resp D (telescope x y z) (∙-closed D d e)

    ∙-cong′ : ∀ {x y u v} → x ≈D y → u ≈D v → (x ∙ u) ≈D (y ∙ v)
    ∙-cong′ {x} {y} {u} {v} d e = resp D (trans (swap4 x (y ⁻¹) u (v ⁻¹)) (∙-congˡ (⁻¹-∙-comm y v))) (∙-closed D d e)

    ⁻¹-cong′ : ∀ {x y} → x ≈D y → (x ⁻¹) ≈D (y ⁻¹)
    ⁻¹-cong′ {x} {y} d = resp D (trans (sym (⁻¹-∙-comm x (y ⁻¹))) (∙-congˡ (trans (⁻¹-involutive y) (sym (⁻¹-involutive y))))) (⁻¹-closed D d)

  _/_ : AbelianGroup c p
  _/_ = record
    { Carrier = A ; _≈_ = _≈D_ ; _∙_ = _∙_ ; ε = ε ; _⁻¹ = _⁻¹
    ; isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = lift refl ; sym = sym′ ; trans = trans′ }
              ; ∙-cong = ∙-cong′ }
            ; assoc = λ x y z → lift (assoc x y z) }
          ; identity = (λ x → lift (identityˡ x)) , (λ x → lift (identityʳ x)) }
        ; inverse = (λ x → lift (inverseˡ x)) , (λ x → lift (inverseʳ x))
        ; ⁻¹-cong = ⁻¹-cong′ }
      ; comm = λ x y → lift (comm x y) } }

  -- A subgroup containing D descends to G/D.
  sub/ : ∀ {q} (S : Subgroup q) → (∀ {x} → member D x → member S x) → DC.Subgroup _/_ (p ⊔ q)
  sub/ S D⊆S = record
    { member = λ x → Level.Lift p (member S x)
    ; ε-closed = Level.lift (ε-closed S)
    ; ∙-closed = λ (Level.lift a) (Level.lift b) → Level.lift (∙-closed S a b)
    ; ⁻¹-closed = λ (Level.lift a) → Level.lift (⁻¹-closed S a)
    ; resp = λ {x} {y} d (Level.lift a) → Level.lift
        (resp S (trans (sym (assoc x (x ⁻¹) y)) (trans (∙-congʳ (inverseʳ x)) (identityˡ y)))
          (∙-closed S a (D⊆S (resp D (trans (sym (⁻¹-∙-comm x (y ⁻¹))) (∙-congˡ (⁻¹-involutive y))) (⁻¹-closed D d))))) }
