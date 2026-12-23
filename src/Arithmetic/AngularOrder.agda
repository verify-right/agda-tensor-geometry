{-# OPTIONS --safe --without-K #-}
-- Transitivity of angular order on the upper half-plane.
--
-- For vectors x, y, z with Upper (Arithmetic.ProjectionChain) the identity
--
--   y₂ · cross x z = cross x y · z₂ + cross y z · x₂
--
-- (a Plücker relation) gives: cross x y ≥ 0 and cross y z ≥ 0 imply
-- cross x z ≥ 0. If y₂ > 0 all terms of the right side are nonnegative and
-- y₂ > 0 is divided out; if y₂ = 0 then y points in the positive x-direction,
-- cross x y ≥ 0 forces x₂ = 0, and cross x z = x₁z₂ ≥ 0.
-- The weak order `Sorted` is therefore transitive on `Upper`, with no angle
-- function and no division.
module Arithmetic.AngularOrder where

open import Arithmetic.ProjectionChain using (Vec; Upper; Sorted; cross)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; nonPositive; positive; negative; Positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Negation.Core using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  0≤upper₂ : ∀ {x} → Upper x → 0ℚ ≤ proj₂ x
  0≤upper₂ (inj₁ h)          = Q.<⇒≤ h
  0≤upper₂ (inj₂ (refl , _)) = Q.≤-refl

-- The Plücker relation.
plucker : ∀ x₁ x₂ y₁ y₂ z₁ z₂ →
  y₂ * (x₁ * z₂ - x₂ * z₁) ≡
  (x₁ * y₂ - x₂ * y₁) * z₂ + (y₁ * z₂ - y₂ * z₁) * x₂
plucker = solve-∀

-- Dividing a nonnegative product by a positive factor.
private
  pos-div : ∀ {a b} → 0ℚ < a → 0ℚ ≤ a * b → 0ℚ ≤ b
  pos-div {a} {b} 0<a h with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = ⊥-elim (Q.≤⇒≯ h
        (Q.negative⁻¹ (a * b) {{Q.pos*neg⇒neg a {{positive 0<a}} b {{negative b<0}}}}))
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

-- A vector pointing along the positive x-axis cannot follow, in the weak
-- order, a vector with positive second coordinate.
private
  no-lift : ∀ {x₁ x₂ y₁} → 0ℚ < x₂ → 0ℚ < y₁ → 0ℚ ≤ x₁ * 0ℚ - x₂ * y₁ → ⊥
  no-lift {x₁} {x₂} {y₁} 0<x₂ 0<y₁ h = Q.<-irrefl refl
    (Q.<-≤-trans (Q.<-≤-trans (Q.<-≤-trans lt (Q.≤-reflexive (Q.+-inverseʳ t))) Q.≤-refl) Q.≤-refl)
    where
    t = x₂ * y₁
    0<t : 0ℚ < t
    0<t = Q.positive⁻¹ t {{Q.pos*pos⇒pos x₂ {{positive 0<x₂}} y₁ {{positive 0<y₁}}}}
    h′ : 0ℚ ≤ - t
    h′ = Q.≤-trans h (Q.≤-reflexive (go x₁ x₂ y₁))
      where
      go : ∀ x₁ x₂ y₁ → x₁ * 0ℚ - x₂ * y₁ ≡ - (x₂ * y₁)
      go = solve-∀
    lt : 0ℚ + 0ℚ < t + (- t)
    lt = Q.+-mono-<-≤ 0<t h′

  last-step : ∀ {x₁ z₁ z₂} → 0ℚ < x₁ → 0ℚ ≤ z₂ → 0ℚ ≤ x₁ * z₂ - 0ℚ * z₁
  last-step {x₁} {z₁} {z₂} 0<x₁ 0≤z₂ =
    Q.≤-trans (nn* (Q.<⇒≤ 0<x₁) 0≤z₂) (Q.≤-reflexive (sym (go x₁ z₁ z₂)))
    where
    go : ∀ x₁ z₁ z₂ → x₁ * z₂ - 0ℚ * z₁ ≡ x₁ * z₂
    go = solve-∀

-- Transitivity of the weak angular order on Upper.
sorted-trans : ∀ {x y z} → Upper x → Upper y → Upper z →
  Sorted x y → Sorted y z → Sorted x z
sorted-trans {x₁ , x₂} {y₁ , y₂} {z₁ , z₂} ux uy uz sxy syz with uy
... | inj₁ 0<y₂ = pos-div 0<y₂
      (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ (nn* sxy (0≤upper₂ uz)) (nn* syz (0≤upper₂ ux))))
                 (Q.≤-reflexive (sym (plucker x₁ x₂ y₁ y₂ z₁ z₂))))
... | inj₂ (refl , 0<y₁) with ux
...   | inj₁ 0<x₂ = ⊥-elim (no-lift {x₁} {x₂} {y₁} 0<x₂ 0<y₁ sxy)
...   | inj₂ (refl , 0<x₁) = last-step {x₁} {z₁} {z₂} 0<x₁ (0≤upper₂ uz)
