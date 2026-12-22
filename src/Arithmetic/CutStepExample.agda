{-# OPTIONS --safe --without-K #-}
-- Interface check for Arithmetic.CutStep on three sites.
--
-- The price and the width are both the zero function, so every
-- hypothesis of the cutting step holds and the conclusion is
-- 0 + 0 ≤ 0. This example only shows that the hypotheses of `Step` are
-- inhabited and compose; it does not exercise a nonzero price. Z = {a, b},
-- the added site is z, and the cut line passes through z with a
-- positive and b negative. K = {z}, so the seam endpoints are p = q = z.
module Arithmetic.CutStepExample where

open import Arithmetic.CutStep {3} using (module Setting)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖; closedSide⁺; closedSide⁻; meet)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∪_; _∩_; _∈_; _⊆_; Nonempty; inside; outside)
open import Data.Fin.Subset.Properties using (x∈⁅y⁆⇒x≡y)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _≤_)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)

private
  a b z : Fin 3
  a = zero
  b = suc zero
  z = suc (suc zero)

  Z C : Subset 3
  Z = inside ∷ inside ∷ outside ∷ []
  C = ⁅ z ⁆

  signs : Vec Sign 3
  signs = ⊕ ∷ ⊖ ∷ 0s ∷ []

  δ₀ : Subset 3 → ℚ
  δ₀ _ = 0ℚ

  w₀ : Subset 3 → ℚ
  w₀ _ = 0ℚ

  zero-sum : 0ℚ + 0ℚ ≤ 0ℚ
  zero-sum = Q.≤-refl

  z∈K : z ∈ meet signs Z C
  z∈K = there (there here)

  sub₀ : ∀ (A B : Subset 3) → Nonempty (A ∩ B) →
    (δ₀ (A ∪ B) + δ₀ (A ∩ B)) ≤ (δ₀ A + δ₀ B)
  sub₀ _ _ _ = Q.≤-refl
  point₀ : ∀ i → δ₀ ⁅ i ⁆ ≡ 0ℚ
  point₀ _ = refl
  grows₀ : ∀ {A B} → Nonempty A → A ⊆ B → δ₀ A ≤ δ₀ B
  grows₀ _ _ = Q.≤-refl
  cancel₀ : ∀ (B : Subset 3) → Nonempty B → ∀ x y → (x + δ₀ B) ≤ (y + δ₀ B) → x ≤ y
  cancel₀ B _ x y h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ x)))
    (Q.≤-trans h (Q.≤-reflexive (Q.+-identityʳ y)))

  module St = Setting δ₀ sub₀ point₀ grows₀ cancel₀ w₀

  between₀ : ∀ {p z q : Fin 3} → St.Between p z q
  between₀ = Q.≤-refl

module Cut = St.Step signs Z C (a , here)
  (λ {x} h → subst (St.Hull Z) (sym (x∈⁅y⁆⇒x≡y z h))
    (St.Hull.segment {Z} {a} {z} {b} (St.Hull.given {Z} {a} here) (St.Hull.given {Z} {b} (there here)) (between₀ {a} {z} {b})))
  z z z∈K z∈K (λ {x} _ → between₀ {z} {x} {z}) refl refl refl

-- e(Z⁺) + e(Z⁻) ≤ e(Z), here 0 + 0 ≤ 0.
cutting-zero : St.e (closedSide⁺ signs Z C) + St.e (closedSide⁻ signs Z C) ≤ St.e Z
cutting-zero = Cut.cutting
