{-# OPTIONS --safe --without-K #-}
-- The ℓ^∞ length as a weighted sum of absolute linear forms:
--
--   cab D∞ (x , y) = ∣x∣ ⊔ ∣y∣,   D∞ = [((1,1),½), ((1,−1),½)],
--
-- i.e. ½|x+y| + ½|x−y| = max(|x|,|y|)  (D∞ of Arithmetic.WeightedAbsLength).
-- Proof: reduce to x,y ≥ 0 by sign symmetry, then compare x with y.
module Arithmetic.LInfIdentity where

open import Arithmetic.WeightedAbsLength using (D∞)
open import Data.Product.Base using (_,_)
open import Arithmetic.ZonogonWidth using (cab)
open import Arithmetic.PolygonWidthIdentity using (½)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; ∣_∣; -_; _≤_; _⊔_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

private
  F : ℚ → ℚ → ℚ
  F x y = ½ * ∣ x + y ∣ + ½ * ∣ x + (- y) ∣

  plus-minus : ∀ x y → ½ * (x + y) + ½ * (x + (- y)) ≡ x
  plus-minus = solve-∀

  plus-minus′ : ∀ x y → ½ * (x + y) + ½ * (y + (- x)) ≡ y
  plus-minus′ = solve-∀

  nonneg-sum : ∀ {x y} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x + y
  nonneg-sum 0≤x 0≤y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ 0≤x 0≤y)

  sub-nonneg : ∀ {x y} → y ≤ x → 0ℚ ≤ x + (- y)
  sub-nonneg {x} {y} y≤x =
    Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ y))) (Q.+-mono-≤ y≤x (Q.≤-refl { - y }))

  neg-neg : ∀ x → - (- x) ≡ x
  neg-neg = solve-∀

  abs-flip : ∀ {x y} → x ≤ y → ∣ x + (- y) ∣ ≡ y + (- x)
  abs-flip {x} {y} x≤y =
    trans (trans (sym (Q.∣-p∣≡∣p∣ _)) (cong ∣_∣ (flip x y)))
          (Q.0≤p⇒∣p∣≡p (sub-nonneg x≤y))
    where flip : ∀ x y → - (x + (- y)) ≡ y + (- x)
          flip = solve-∀

-- x ≥ y ≥ 0
core-≥ : ∀ x y → 0ℚ ≤ y → y ≤ x → F x y ≡ x
core-≥ x y 0≤y y≤x =
  trans (cong₂ _+_ (cong (½ *_) (Q.0≤p⇒∣p∣≡p (nonneg-sum 0≤x 0≤y)))
                   (cong (½ *_) (Q.0≤p⇒∣p∣≡p (sub-nonneg y≤x))))
        (plus-minus x y)
  where 0≤x = Q.≤-trans 0≤y y≤x

-- 0 ≤ x ≤ y
core-≤ : ∀ x y → 0ℚ ≤ x → x ≤ y → F x y ≡ y
core-≤ x y 0≤x x≤y =
  trans (cong₂ _+_ (cong (½ *_) (Q.0≤p⇒∣p∣≡p (nonneg-sum 0≤x 0≤y)))
                   (cong (½ *_) (abs-flip x≤y)))
        (plus-minus′ x y)
  where 0≤y = Q.≤-trans 0≤x x≤y

core : ∀ x y → 0ℚ ≤ x → 0ℚ ≤ y → F x y ≡ x ⊔ y
core x y 0≤x 0≤y with Q.≤-total x y
... | inj₁ x≤y = trans (core-≤ x y 0≤x x≤y) (sym (Q.p≤q⇒p⊔q≡q x≤y))
... | inj₂ y≤x = trans (core-≥ x y 0≤y y≤x) (sym (Q.p≥q⇒p⊔q≡p y≤x))

-- sign symmetry: F is even in each argument
private
  e₁ : ∀ x y → - x + y ≡ - (x + (- y))
  e₁ = solve-∀

  e₂ : ∀ x y → - x + (- y) ≡ - (x + y)
  e₂ = solve-∀

  abs-nonpos : ∀ {x} → x ≤ 0ℚ → ∣ x ∣ ≡ - x
  abs-nonpos {x} x≤0 =
    trans (sym (Q.∣-p∣≡∣p∣ x)) (Q.0≤p⇒∣p∣≡p (Q.≤-trans (Q.≤-reflexive refl) (Q.neg-antimono-≤ x≤0)))

F-neg₁ : ∀ x y → F (- x) y ≡ F x y
F-neg₁ x y =
  trans (cong₂ _+_ (cong (½ *_) (trans (cong ∣_∣ (e₁ x y)) (Q.∣-p∣≡∣p∣ _)))
                   (cong (½ *_) (trans (cong ∣_∣ (e₂ x y)) (Q.∣-p∣≡∣p∣ _))))
        (Q.+-comm (½ * ∣ x + (- y) ∣) (½ * ∣ x + y ∣))

F-neg₂ : ∀ x y → F x (- y) ≡ F x y
F-neg₂ x y = trans (cong (λ z → ½ * ∣ x + (- y) ∣ + ½ * ∣ x + z ∣) (neg-neg y)) (Q.+-comm (½ * ∣ x + (- y) ∣) (½ * ∣ x + y ∣))

F-abs₁ : ∀ x y → F ∣ x ∣ y ≡ F x y
F-abs₁ x y with Q.≤-total 0ℚ x
... | inj₁ 0≤x = cong (λ z → F z y) (Q.0≤p⇒∣p∣≡p 0≤x)
... | inj₂ x≤0 = trans (cong (λ z → F z y) (abs-nonpos x≤0)) (F-neg₁ x y)

F-abs₂ : ∀ x y → F x ∣ y ∣ ≡ F x y
F-abs₂ x y with Q.≤-total 0ℚ y
... | inj₁ 0≤y = cong (F x) (Q.0≤p⇒∣p∣≡p 0≤y)
... | inj₂ y≤0 = trans (cong (F x) (abs-nonpos y≤0)) (F-neg₂ x y)

-- ½|x+y| + ½|x−y| = max(|x|,|y|)
F≡max : ∀ x y → F x y ≡ ∣ x ∣ ⊔ ∣ y ∣
F≡max x y = trans (sym (trans (F-abs₁ x ∣ y ∣) (F-abs₂ x y)))
                  (core ∣ x ∣ ∣ y ∣ (Q.0≤∣p∣ x) (Q.0≤∣p∣ y))

cab-D∞ : ∀ x y → cab D∞ (x , y) ≡ ∣ x ∣ ⊔ ∣ y ∣
cab-D∞ x y = trans (cong₂ _+_ (cong (λ w → ½ * ∣ w ∣) (p x y))
                              (trans (Q.+-identityʳ _) (cong (λ w → ½ * ∣ w ∣) (m x y))))
                   (F≡max x y)
  where p : ∀ x y → 1ℚ * x + 1ℚ * y ≡ x + y
        p = solve-∀
        m : ∀ x y → 1ℚ * x + (- 1ℚ) * y ≡ x + (- y)
        m = solve-∀
