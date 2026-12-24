{-# OPTIONS --safe --without-K #-}
-- Three points on a segment are collinear.
--
-- Theorem `line3`. If p ≠ q and x, y, z all lie on the line through p, q (orient p q t = 0),
-- then orient x y z = 0.
-- Proof. Write α = orient p q x, β = orient p q y, γ = orient p q z and d = q − p. The identity
-- cross(v, w)·u + cross(w, u)·v + cross(u, v)·w = 0 of the plane gives
--     d₁ · orient x y z = α (z₁ − y₁) + β (x₁ − z₁) + γ (y₁ − x₁),
--     d₂ · orient x y z = α (z₂ − y₂) + β (x₂ − z₂) + γ (y₂ − x₂).
-- With α = β = γ = 0 and d ≠ 0 one of d₁, d₂ is a nonzero factor of orient x y z.
--
-- Theorem `seg3`. Seg a c x, Seg a c y, Seg a c z imply orient x y z = 0.
module Arithmetic.SegmentCollinear where

open import Arithmetic.ConvexSplit using (Point; add; diff; scale)
open import Arithmetic.Orientation using (orient; orient-same₁)
open import Arithmetic.Segment using (Seg; seg-orient)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; 1/_; _+_; _-_; _*_; negative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_)

private
  id₁ : ∀ p₁ p₂ q₁ q₂ x₁ x₂ y₁ y₂ z₁ z₂ →
    (q₁ - p₁) * ((y₁ - x₁) * (z₂ - x₂) - (y₂ - x₂) * (z₁ - x₁)) ≡
    ((q₁ - p₁) * (x₂ - p₂) - (q₂ - p₂) * (x₁ - p₁)) * (z₁ - y₁)
    + ((q₁ - p₁) * (y₂ - p₂) - (q₂ - p₂) * (y₁ - p₁)) * (x₁ - z₁)
    + ((q₁ - p₁) * (z₂ - p₂) - (q₂ - p₂) * (z₁ - p₁)) * (y₁ - x₁)
  id₁ = solve-∀

  id₂ : ∀ p₁ p₂ q₁ q₂ x₁ x₂ y₁ y₂ z₁ z₂ →
    (q₂ - p₂) * ((y₁ - x₁) * (z₂ - x₂) - (y₂ - x₂) * (z₁ - x₁)) ≡
    ((q₁ - p₁) * (x₂ - p₂) - (q₂ - p₂) * (x₁ - p₁)) * (z₂ - y₂)
    + ((q₁ - p₁) * (y₂ - p₂) - (q₂ - p₂) * (y₁ - p₁)) * (x₂ - z₂)
    + ((q₁ - p₁) * (z₂ - p₂) - (q₂ - p₂) * (z₁ - p₁)) * (y₂ - x₂)
  id₂ = solve-∀

  zero-sum : ∀ a b c → a ≡ 0ℚ → b ≡ 0ℚ → c ≡ 0ℚ → ∀ u v w → a * u + b * v + c * w ≡ 0ℚ
  zero-sum a b c refl refl refl u v w = zeros u v w
    where
    zeros : ∀ u v w → 0ℚ * u + 0ℚ * v + 0ℚ * w ≡ 0ℚ
    zeros = solve-∀

  sub-zero : ∀ a b → a - b ≡ 0ℚ → a ≡ b
  sub-zero a b e = trans (sym (go a b)) (trans (cong (_+ b) e) (Q.+-identityˡ b))
    where
    go : ∀ a b → (a - b) + b ≡ a
    go = solve-∀

  inv : ∀ d → ¬ d ≡ 0ℚ → ∃ λ i → i * d ≡ 1ℚ
  inv d nz with Q.<-cmp d 0ℚ
  ... | tri< lt _ _ = 1/_ d {{Q.neg⇒nonZero d {{negative lt}}}} , Q.*-inverseˡ d {{Q.neg⇒nonZero d {{negative lt}}}}
  ... | tri≈ _ e _ = ⊥-elim (nz e)
  ... | tri> _ _ gt = 1/_ d {{Q.pos⇒nonZero d {{positive gt}}}} , Q.*-inverseˡ d {{Q.pos⇒nonZero d {{positive gt}}}}

  mul-zero : ∀ d o → ¬ d ≡ 0ℚ → d * o ≡ 0ℚ → o ≡ 0ℚ
  mul-zero d o nz e with inv d nz
  ... | i , ie = trans (sym (Q.*-identityˡ o)) (trans (cong (_* o) (sym ie))
    (trans (Q.*-assoc i d o) (trans (cong (i *_) e) (Q.*-zeroʳ i))))

line3 : ∀ {p q x y z : Point} → ¬ p ≡ q →
  orient p q x ≡ 0ℚ → orient p q y ≡ 0ℚ → orient p q z ≡ 0ℚ → orient x y z ≡ 0ℚ
line3 {p₁ , p₂} {q₁ , q₂} {x₁ , x₂} {y₁ , y₂} {z₁ , z₂} ne ox oy oz with q₁ - p₁ Q.≟ 0ℚ | q₂ - p₂ Q.≟ 0ℚ
... | no n₁ | _ = mul-zero (q₁ - p₁) (orient (x₁ , x₂) (y₁ , y₂) (z₁ , z₂)) n₁
  (trans (id₁ p₁ p₂ q₁ q₂ x₁ x₂ y₁ y₂ z₁ z₂)
    (zero-sum (orient (p₁ , p₂) (q₁ , q₂) (x₁ , x₂)) (orient (p₁ , p₂) (q₁ , q₂) (y₁ , y₂)) (orient (p₁ , p₂) (q₁ , q₂) (z₁ , z₂))
      ox oy oz (z₁ - y₁) (x₁ - z₁) (y₁ - x₁)))
... | yes _ | no n₂ = mul-zero (q₂ - p₂) (orient (x₁ , x₂) (y₁ , y₂) (z₁ , z₂)) n₂
  (trans (id₂ p₁ p₂ q₁ q₂ x₁ x₂ y₁ y₂ z₁ z₂)
    (zero-sum (orient (p₁ , p₂) (q₁ , q₂) (x₁ , x₂)) (orient (p₁ , p₂) (q₁ , q₂) (y₁ , y₂)) (orient (p₁ , p₂) (q₁ , q₂) (z₁ , z₂))
      ox oy oz (z₂ - y₂) (x₂ - z₂) (y₂ - x₂)))
... | yes e₁ | yes e₂ = ⊥-elim (ne (cong₂ _,_ (sym (sub-zero q₁ p₁ e₁)) (sym (sub-zero q₂ p₂ e₂))))

-- A segment of length zero is a point.
seg-point : ∀ {a x} → Seg a a x → x ≡ a
seg-point {a₁ , a₂} {x} (t , _ , _ , refl) = cong₂ _,_ (go a₁) (go a₂)
  where
  go : ∀ a → a + t * (a - a) ≡ a
  go a = trans (cong (a +_) (trans (cong (t *_) (Q.+-inverseʳ a)) (Q.*-zeroʳ t))) (Q.+-identityʳ a)

_≟P_ : (u v : Point) → Dec (u ≡ v)
(u₁ , u₂) ≟P (v₁ , v₂) with u₁ Q.≟ v₁ | u₂ Q.≟ v₂
... | yes refl | yes refl = yes refl
... | no n | _ = no (λ { refl → n refl })
... | _ | no n = no (λ { refl → n refl })

private
  seg3′ : ∀ {a c x y z} → Dec (a ≡ c) → Seg a c x → Seg a c y → Seg a c z → orient x y z ≡ 0ℚ
  seg3′ {a} {c} {x} {y} {z} (no ne) sx sy sz = line3 {a} {c} {x} {y} {z} ne (seg-orient {a} {c} {x} sx) (seg-orient {a} {c} {y} sy) (seg-orient {a} {c} {z} sz)
  seg3′ {a} {.a} {x} {y} {z} (yes refl) sx sy sz = go (seg-point sx) (seg-point sy) (seg-point sz)
    where
    go : x ≡ a → y ≡ a → z ≡ a → orient x y z ≡ 0ℚ
    go refl refl refl = orient-same₁ x x

-- Theorem. Three points of a segment are collinear.
seg3 : ∀ {a c x y z} → Seg a c x → Seg a c y → Seg a c z → orient x y z ≡ 0ℚ
seg3 {a} {c} = seg3′ (a ≟P c)
