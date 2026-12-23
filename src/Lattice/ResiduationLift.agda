{-# OPTIONS --safe --without-K #-}
-- Residuation along α with a lifting hypothesis: α (transfer F B) ≈ B ∧ α F.
--
-- Without further hypotheses `Lattice.Residuation` gives only
--     α (transfer F b) ≤ b ∧ α F.                                  (`image-≤`)
-- Equality needs the lifting hypothesis at (F , b): the element b ∧ α F is the
-- image α x of some x ≤ F. Then x ≤ F, α x ≤ b, so x is admissible, x ≤ transfer F b,
-- and b ∧ α F = α x ≤ α (transfer F b)                            (`image-≈`).
-- The hypothesis holds for image maps on subgroup lattices (every subgroup of an
-- image is an image) and fails in general: on the chain ℕ, α n = 2n, F = b = 3 gives
-- b ∧ α F = 3 but α (transfer F b) = 2 (see `ResiduationLiftExample`).
-- Reference: G. Birkhoff, Lattice Theory, 3rd ed., AMS Colloquium Publ. 25,
--   1967, Ch. IV §5 (residuated maps); the lifting hypothesis is the condition
--   under which the Galois-connection image of the residual meets the target.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.ResiduationLift {c ℓ₁ ℓ₂ c′ ℓ₁′ ℓ₂′}
  (L : Lattice c ℓ₁ ℓ₂) (M : Lattice c′ ℓ₁′ ℓ₂′) where

open import Data.List.Base using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
private
  module A = Lattice L
  module B = Lattice M

module _
  (_≤?_ : Decidable A._≤_) (_≤?′_ : Decidable B._≤_)
  (⊥ : A.Carrier) (⊥-least : ∀ x → ⊥ A.≤ x)
  (α : A.Carrier → B.Carrier)
  (α-mono : ∀ {x y} → x A.≤ y → α x B.≤ α y)
  (α-∨ : ∀ x y → α (x A.∨ y) B.≤ α x B.∨ α y)
  (α-⊥ : ∀ b → α ⊥ B.≤ b)
  (elems : List A.Carrier)
  where

  open import Lattice.Residuation L M

  private
    T : A.Carrier → B.Carrier → A.Carrier
    T F b = transfer _≤?_ _≤?′_ ⊥ ⊥-least α α-mono α-∨ α-⊥ F b elems

    sound : ∀ F b {x} → x A.≤ T F b → x A.≤ F × α x B.≤ b
    sound F b = transfer-sound _≤?_ _≤?′_ ⊥ ⊥-least α α-mono α-∨ α-⊥ F b elems

    comp : ∀ F b {x} → Any (x A.≈_) elems → x A.≤ F → α x B.≤ b → x A.≤ T F b
    comp F b {x} h xF αxb =
      transfer-complete _≤?_ _≤?′_ ⊥ ⊥-least α α-mono α-∨ α-⊥ F b h (xF , αxb)

  -- Without lifting: the image of the transfer lies below b ∧ α F.
  image-≤ : ∀ F b → α (T F b) B.≤ b B.∧ α F
  image-≤ F b = B.∧-greatest
    (proj₂ (sound F b A.refl))
    (α-mono (proj₁ (sound F b A.refl)))

  -- With the lifting hypothesis at (F , b): equality.
  -- `covers`: the enumeration lists every element below F.
  image-≈ : ∀ F b
    → (covers : ∀ x → x A.≤ F → Any (x A.≈_) elems)
    → (lift : Σ A.Carrier (λ x → x A.≤ F × α x B.≈ b B.∧ α F))
    → α (T F b) B.≈ b B.∧ α F
  image-≈ F b covers (x , xF , αx≈) = B.antisym (image-≤ F b)
    (B.trans (B.reflexive (B.Eq.sym αx≈)) (α-mono (comp F b (covers x xF) xF (B.trans (B.reflexive αx≈) (B.x∧y≤x b (α F))))))

  -- The lifting hypothesis in its downward-closed form: every y ≤ b ∧ α F is an image of some x ≤ F.
  Lifting : A.Carrier → B.Carrier → Set _
  Lifting F b = ∀ y → y B.≤ b B.∧ α F → Σ A.Carrier (λ x → x A.≤ F × α x B.≈ y)

  image-≈′ : ∀ F b → (∀ x → x A.≤ F → Any (x A.≈_) elems) → Lifting F b → α (T F b) B.≈ b B.∧ α F
  image-≈′ F b cv l = image-≈ F b cv (let x , xF , e = l (b B.∧ α F) B.refl in x , xF , e)
