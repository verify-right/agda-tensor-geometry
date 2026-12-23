{-# OPTIONS --safe --without-K #-}
-- Points of a line between two of its points.
--
-- Let ⟨u,u⟩ > 0 and put vd p = u₂p₁ − u₁p₂. A point p is determined by
-- (⟨u,p⟩, vd p), because ⟨u,u⟩ p = ⟨u,p⟩ u + vd p (u₂, −u₁).
--
-- Theorem `between`. If x₁, x₂, z lie on ⟨u,·⟩ = c and vd x₁ ≤ vd z ≤ vd x₂,
-- then z = αx₁ + βx₂ with α, β ≥ 0 and α + β = 1.
module Arithmetic.ClipLineSegment where

open import Arithmetic.ClipZeroOrder using (vd)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Empty using (⊥-elim)

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} x y = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative x}} b {{nonNegative y}}}}

  -- (⟨u,·⟩, vd) determine a point
  det₁ : ∀ u₁ u₂ p₁ p₂ q₁ q₂ → u₁ * p₁ + u₂ * p₂ ≡ u₁ * q₁ + u₂ * q₂ → u₂ * p₁ - u₁ * p₂ ≡ u₂ * q₁ - u₁ * q₂ →
    (u₁ * u₁ + u₂ * u₂) * p₁ ≡ (u₁ * u₁ + u₂ * u₂) * q₁
  det₁ u₁ u₂ p₁ p₂ q₁ q₂ d v = trans (id u₁ u₂ p₁ p₂) (trans (cong₂ (λ a b → u₁ * a + u₂ * b) d v) (sym (id u₁ u₂ q₁ q₂)))
    where
    id : ∀ u₁ u₂ p₁ p₂ → (u₁ * u₁ + u₂ * u₂) * p₁ ≡ u₁ * (u₁ * p₁ + u₂ * p₂) + u₂ * (u₂ * p₁ - u₁ * p₂)
    id = solve-∀

  det₂ : ∀ u₁ u₂ p₁ p₂ q₁ q₂ → u₁ * p₁ + u₂ * p₂ ≡ u₁ * q₁ + u₂ * q₂ → u₂ * p₁ - u₁ * p₂ ≡ u₂ * q₁ - u₁ * q₂ →
    (u₁ * u₁ + u₂ * u₂) * p₂ ≡ (u₁ * u₁ + u₂ * u₂) * q₂
  det₂ u₁ u₂ p₁ p₂ q₁ q₂ d v = trans (id u₁ u₂ p₁ p₂) (trans (cong₂ (λ a b → u₂ * a - u₁ * b) d v) (sym (id u₁ u₂ q₁ q₂)))
    where
    id : ∀ u₁ u₂ p₁ p₂ → (u₁ * u₁ + u₂ * u₂) * p₂ ≡ u₂ * (u₁ * p₁ + u₂ * p₂) - u₁ * (u₂ * p₁ - u₁ * p₂)
    id = solve-∀

  cancel : ∀ {n a b} → 0ℚ < n → n * a ≡ n * b → a ≡ b
  cancel {n} {a} {b} 0<n h with Q.<-cmp a b
  ... | tri≈ _ e _ = e
  ... | tri< a<b _ _ = ⊥-elim (Q.<-irrefl h (Q.*-monoʳ-<-pos n {{positive 0<n}} a<b))
  ... | tri> _ _ b<a = ⊥-elim (Q.<-irrefl (sym h) (Q.*-monoʳ-<-pos n {{positive 0<n}} b<a))

  point≡ : ∀ {u₁ u₂ p q} → 0ℚ < u₁ * u₁ + u₂ * u₂ → dot (u₁ , u₂) p ≡ dot (u₁ , u₂) q → vd (u₁ , u₂) p ≡ vd (u₁ , u₂) q → p ≡ q
  point≡ {u₁} {u₂} {p₁ , p₂} {q₁ , q₂} n d v = cong₂ _,_ (cancel n (det₁ u₁ u₂ p₁ p₂ q₁ q₂ d v)) (cancel n (det₂ u₁ u₂ p₁ p₂ q₁ q₂ d v))

  lin-dot : ∀ u₁ u₂ α β x₁ x₂ y₁ y₂ → u₁ * (α * x₁ + β * y₁) + u₂ * (α * x₂ + β * y₂) ≡ α * (u₁ * x₁ + u₂ * x₂) + β * (u₁ * y₁ + u₂ * y₂)
  lin-dot = solve-∀

  lin-vd : ∀ u₁ u₂ α β x₁ x₂ y₁ y₂ → u₂ * (α * x₁ + β * y₁) - u₁ * (α * x₂ + β * y₂) ≡ α * (u₂ * x₁ - u₁ * x₂) + β * (u₂ * y₁ - u₁ * y₂)
  lin-vd = solve-∀

  comb : ∀ {u₁ u₂ c α β x₁ x₂} → 0ℚ < u₁ * u₁ + u₂ * u₂ → α + β ≡ 1ℚ → dot (u₁ , u₂) x₁ ≡ c → dot (u₁ , u₂) x₂ ≡ c →
    ∀ z → dot (u₁ , u₂) z ≡ c → α * vd (u₁ , u₂) x₁ + β * vd (u₁ , u₂) x₂ ≡ vd (u₁ , u₂) z →
    z ≡ add (scale α x₁) (scale β x₂)
  comb {u₁} {u₂} {c} {α} {β} {x₁ , x₂} {y₁ , y₂} n s d₁ d₂ z dz vz = point≡ {u₁} {u₂} {z} {add (scale α (x₁ , x₂)) (scale β (y₁ , y₂))} n
    (trans dz (sym (trans (lin-dot u₁ u₂ α β x₁ x₂ y₁ y₂)
       (trans (cong₂ (λ a b → α * a + β * b) d₁ d₂) (trans (sym (Q.*-distribʳ-+ c α β)) (trans (cong (_* c) s) (Q.*-identityˡ c)))))))
    (trans (sym vz) (sym (lin-vd u₁ u₂ α β x₁ x₂ y₁ y₂)))

private
  interp : ∀ κ v₁ v₂ vz → κ * (v₂ - v₁) ≡ 1ℚ →
    (κ * (v₂ - vz)) * v₁ + (κ * (vz - v₁)) * v₂ ≡ vz
  interp κ v₁ v₂ vz h = trans (id κ v₁ v₂ vz) (trans (cong (vz *_) h) (Q.*-identityʳ vz))
    where
    id : ∀ κ v₁ v₂ vz → (κ * (v₂ - vz)) * v₁ + (κ * (vz - v₁)) * v₂ ≡ vz * (κ * (v₂ - v₁))
    id = solve-∀

  split1 : ∀ κ v₁ v₂ vz → κ * (v₂ - v₁) ≡ 1ℚ → κ * (v₂ - vz) + κ * (vz - v₁) ≡ 1ℚ
  split1 κ v₁ v₂ vz h = trans (id κ v₁ v₂ vz) h
    where
    id : ∀ κ v₁ v₂ vz → κ * (v₂ - vz) + κ * (vz - v₁) ≡ κ * (v₂ - v₁)
    id = solve-∀

  sub≥ : ∀ {a b} → a ≤ b → 0ℚ ≤ b - a
  sub≥ {a} {b} h = subst (_≤ b - a) (Q.+-inverseʳ a) (Q.+-mono-≤ h (Q.≤-refl { - a }))

-- Theorem. A point of the line between two others is a convex combination of them.
between : ∀ {u c x₁ x₂ z} → 0ℚ < dot u u → dot u x₁ ≡ c → dot u x₂ ≡ c → dot u z ≡ c →
  vd u x₁ ≤ vd u z → vd u z ≤ vd u x₂ →
  ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × z ≡ add (scale α x₁) (scale β x₂)
between {u₁ , u₂} {c} {x₁} {x₂} {z} n d₁ d₂ dz l r with Q.<-cmp (vd (u₁ , u₂) x₁) (vd (u₁ , u₂) x₂)
... | tri≈ _ e _ = 1ℚ , 0ℚ , Q.nonNegative⁻¹ 1ℚ , Q.≤-refl , Q.+-identityʳ 1ℚ ,
      comb {u₁} {u₂} {c} {1ℚ} {0ℚ} {x₁} {x₂} n (Q.+-identityʳ 1ℚ) d₁ d₂ z dz
        (trans (cong₂ _+_ (Q.*-identityˡ (vd (u₁ , u₂) x₁)) (Q.*-zeroˡ (vd (u₁ , u₂) x₂))) (trans (Q.+-identityʳ (vd (u₁ , u₂) x₁)) (sym zv)))
  where
  zv : vd (u₁ , u₂) z ≡ vd (u₁ , u₂) x₁
  zv = Q.≤-antisym (subst (vd (u₁ , u₂) z ≤_) (sym e) r) l
... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ (Q.≤-trans l r) gt)
... | tri< lt _ _ = α , β , nn* κ≥ (sub≥ r) , nn* κ≥ (sub≥ l) , split1 κ v₁ v₂ vz κd ,
      comb {u₁} {u₂} {c} {α} {β} {x₁} {x₂} n (split1 κ v₁ v₂ vz κd) d₁ d₂ z dz (interp κ v₁ v₂ vz κd)
  where
  v₁ v₂ vz : ℚ
  v₁ = vd (u₁ , u₂) x₁
  v₂ = vd (u₁ , u₂) x₂
  vz = vd (u₁ , u₂) z
  0<d : 0ℚ < v₂ - v₁
  0<d = subst (_< v₂ - v₁) (Q.+-inverseʳ v₁) (Q.+-mono-<-≤ lt (Q.≤-refl { - v₁ }))
  nz = Q.pos⇒nonZero (v₂ - v₁) {{positive 0<d}}
  κ = (1/ (v₂ - v₁)) {{nz}}
  κd : κ * (v₂ - v₁) ≡ 1ℚ
  κd = Q.*-inverseˡ (v₂ - v₁) {{nz}}
  α β : ℚ
  α = κ * (v₂ - vz)
  β = κ * (vz - v₁)
  κ≥ : 0ℚ ≤ κ
  κ≥ = Q.nonNegative⁻¹ κ {{Q.pos⇒nonNeg κ {{Q.1/pos⇒pos (v₂ - v₁) {{positive 0<d}}}}}}
