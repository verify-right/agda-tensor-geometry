{-# OPTIONS --safe --without-K #-}
-- Barycentric coordinates in the rational plane (Cramer's rule).
--
-- For a nondegenerate triangle p q r (D = orient p q r ≠ 0) every point x has
-- the unique affine coordinates
--     β = orient p x r / D,  γ = orient p q x / D,  α = 1 − β − γ,
-- and `bary?` decides whether they are all nonnegative, that is whether
-- x lies in the triangle.  The positive answer builds the weights; the
-- negative one uses uniqueness: any nonnegative representation equals
-- the Cramer coordinates.
module Arithmetic.BarycentricDec where

open import Arithmetic.ConvexSplit using (Point; add; scale; diff)
open import Arithmetic.Orientation using (orient)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; 1/_; ≢-nonZero)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

-- Nonnegative barycentric representation of x over p, q, r.
Bary : Point → Point → Point → Point → Set
Bary p q r x = Σ ℚ λ α → Σ ℚ λ β → Σ ℚ λ γ → 0ℚ ≤ α × 0ℚ ≤ β × 0ℚ ≤ γ × α + (β + γ) ≡ 1ℚ
  × x ≡ add (scale α p) (add (scale β q) (scale γ r))

private
  -- the 2-dimensional Cramer identity: y D = [y v] u + [u y] v, per coordinate
  cr₁ : ∀ u₁ u₂ v₁ v₂ y₁ y₂ → y₁ * (u₁ * v₂ - u₂ * v₁) ≡ (y₁ * v₂ - y₂ * v₁) * u₁ + (u₁ * y₂ - u₂ * y₁) * v₁
  cr₁ = solve-∀
  cr₂ : ∀ u₁ u₂ v₁ v₂ y₁ y₂ → y₂ * (u₁ * v₂ - u₂ * v₁) ≡ (y₁ * v₂ - y₂ * v₁) * u₂ + (u₁ * y₂ - u₂ * y₁) * v₂
  cr₂ = solve-∀

  -- y = β u + γ v gives [y v] = β D and [u y] = γ D
  un₁ : ∀ b g u₁ u₂ v₁ v₂ → ((b * u₁ + g * v₁) * v₂ - (b * u₂ + g * v₂) * v₁) ≡ b * (u₁ * v₂ - u₂ * v₁)
  un₁ = solve-∀
  un₂ : ∀ b g u₁ u₂ v₁ v₂ → (u₁ * (b * u₂ + g * v₂) - u₂ * (b * u₁ + g * v₁)) ≡ g * (u₁ * v₂ - u₂ * v₁)
  un₂ = solve-∀

  -- solving y D = c u + e v for y
  divide : ∀ y D k c e u v → D * k ≡ 1ℚ → y * D ≡ c * u + e * v → y ≡ (c * k) * u + (e * k) * v
  divide y D k c e u v hk h =
    trans (sym (Q.*-identityʳ y)) (trans (cong (y *_) (sym hk)) (trans (assoc y D k)
      (trans (cong (_* k) h) (dist c e u v k))))
    where
    assoc : ∀ y D k → y * (D * k) ≡ (y * D) * k
    assoc = solve-∀
    dist : ∀ c e u v k → (c * u + e * v) * k ≡ (c * k) * u + (e * k) * v
    dist = solve-∀

  -- x = α p + β q + γ r with α + β + γ = 1 gives x − p = β (q − p) + γ (r − p)
  shift : ∀ α β γ p q r x → α + (β + γ) ≡ 1ℚ → x ≡ α * p + (β * q + γ * r) → x - p ≡ β * (q - p) + γ * (r - p)
  shift α β γ p q r x s e = trans (cong (λ z → z - p) e) (trans (cong (λ a → a * p + (β * q + γ * r) - p) hα) (go β γ p q r))
    where
    hα : α ≡ 1ℚ - (β + γ)
    hα = trans (sym (back α (β + γ))) (cong (λ z → z - (β + γ)) s)
      where
      back : ∀ a b → (a + b) - b ≡ a
      back = solve-∀
    go : ∀ β γ p q r → (1ℚ - (β + γ)) * p + (β * q + γ * r) - p ≡ β * (q - p) + γ * (r - p)
    go = solve-∀

  unshift : ∀ b g p q r x → x - p ≡ b * (q - p) + g * (r - p) → x ≡ (1ℚ - (b + g)) * p + (b * q + g * r)
  unshift b g p q r x e = trans (sym (back x p)) (trans (cong (_+ p) e) (go b g p q r))
    where
    back : ∀ x p → (x - p) + p ≡ x
    back = solve-∀
    go : ∀ b g p q r → (b * (q - p) + g * (r - p)) + p ≡ (1ℚ - (b + g)) * p + (b * q + g * r)
    go = solve-∀


private
  inv-of : (p q r : Point) → ¬ orient p q r ≡ 0ℚ → Σ ℚ λ k → orient p q r * k ≡ 1ℚ
  inv-of p q r nz = (1/ orient p q r) {{nzD}} , Q.*-inverseʳ (orient p q r) {{nzD}}
    where
    nzD = ≢-nonZero nz

  unit : ∀ b D k → D * k ≡ 1ℚ → (b * D) * k ≡ b
  unit b D k h = trans (assoc b D k) (trans (cong (b *_) h) (Q.*-identityʳ b))
    where
    assoc : ∀ b D k → (b * D) * k ≡ b * (D * k)
    assoc = solve-∀

-- Cramer coordinates of x over a nondegenerate triangle.
cramer : ∀ p q r x k → orient p q r * k ≡ 1ℚ →
  x ≡ add (scale (1ℚ - (orient p x r * k + orient p q x * k)) p)
        (add (scale (orient p x r * k) q) (scale (orient p q x * k) r))
cramer (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) (x₁ , x₂) k hk = cong₂ _,_
  (unshift (orient (p₁ , p₂) (x₁ , x₂) (r₁ , r₂) * k) (orient (p₁ , p₂) (q₁ , q₂) (x₁ , x₂) * k) p₁ q₁ r₁ x₁ (divide (x₁ - p₁) (orient (p₁ , p₂) (q₁ , q₂) (r₁ , r₂)) k (orient (p₁ , p₂) (x₁ , x₂) (r₁ , r₂)) (orient (p₁ , p₂) (q₁ , q₂) (x₁ , x₂)) (q₁ - p₁) (r₁ - p₁) hk (cr₁ (q₁ - p₁) (q₂ - p₂) (r₁ - p₁) (r₂ - p₂) (x₁ - p₁) (x₂ - p₂))))
  (unshift (orient (p₁ , p₂) (x₁ , x₂) (r₁ , r₂) * k) (orient (p₁ , p₂) (q₁ , q₂) (x₁ , x₂) * k) p₂ q₂ r₂ x₂ (divide (x₂ - p₂) (orient (p₁ , p₂) (q₁ , q₂) (r₁ , r₂)) k (orient (p₁ , p₂) (x₁ , x₂) (r₁ , r₂)) (orient (p₁ , p₂) (q₁ , q₂) (x₁ , x₂)) (q₂ - p₂) (r₂ - p₂) hk (cr₂ (q₁ - p₁) (q₂ - p₂) (r₁ - p₁) (r₂ - p₂) (x₁ - p₁) (x₂ - p₂))))

-- Any barycentric representation has the Cramer coordinates.
unique : ∀ p q r x k α β γ → orient p q r * k ≡ 1ℚ → α + (β + γ) ≡ 1ℚ →
  x ≡ add (scale α p) (add (scale β q) (scale γ r)) →
  orient p x r * k ≡ β × orient p q x * k ≡ γ
unique (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) (x₁ , x₂) k α β γ hk s e =
  trans (cong (_* k) (trans (cong₂ (λ a b → a * (r₂ - p₂) - b * (r₁ - p₁)) sh₁ sh₂) (un₁ β γ (q₁ - p₁) (q₂ - p₂) (r₁ - p₁) (r₂ - p₂)))) (unit β _ k hk) ,
  trans (cong (_* k) (trans (cong₂ (λ a b → (q₁ - p₁) * b - (q₂ - p₂) * a) sh₁ sh₂) (un₂ β γ (q₁ - p₁) (q₂ - p₂) (r₁ - p₁) (r₂ - p₂)))) (unit γ _ k hk)
  where
  sh₁ = shift α β γ p₁ q₁ r₁ x₁ s (cong proj₁ e)
  sh₂ = shift α β γ p₂ q₂ r₂ x₂ s (cong proj₂ e)

-- Membership in a nondegenerate triangle is decidable.
bary? : ∀ p q r x → ¬ orient p q r ≡ 0ℚ → Dec (Bary p q r x)
bary? p q r x nz with inv-of p q r nz
... | k , hk with 0ℚ Q.≤? orient p x r * k | 0ℚ Q.≤? orient p q x * k
  | 0ℚ Q.≤? (1ℚ - (orient p x r * k + orient p q x * k))
... | yes 0≤β | yes 0≤γ | yes 0≤α = yes (_ , _ , _ , 0≤α , 0≤β , 0≤γ , sum (orient p x r * k) (orient p q x * k) , cramer p q r x k hk)
  where
  sum : ∀ b g → (1ℚ - (b + g)) + (b + g) ≡ 1ℚ
  sum = solve-∀
... | no ¬β | _ | _ = no (λ { (α , β , γ , _ , 0≤β , _ , s , e) → ¬β (subst (0ℚ ≤_) (sym (proj₁ (unique p q r x k α β γ hk s e))) 0≤β) })
... | _ | no ¬γ | _ = no (λ { (α , β , γ , _ , _ , 0≤γ , s , e) → ¬γ (subst (0ℚ ≤_) (sym (proj₂ (unique p q r x k α β γ hk s e))) 0≤γ) })
... | _ | _ | no ¬α = no (λ { (α , β , γ , 0≤α , _ , _ , s , e) → ¬α (subst (0ℚ ≤_) (sym (αeq α β γ s (unique p q r x k α β γ hk s e))) 0≤α) })
  where
  αeq : ∀ α β γ → α + (β + γ) ≡ 1ℚ → (orient p x r * k ≡ β × orient p q x * k ≡ γ) →
    1ℚ - (orient p x r * k + orient p q x * k) ≡ α
  αeq α β γ s (eb , eg) = trans (cong₂ (λ b g → 1ℚ - (b + g)) eb eg) (sym (trans (sym (back α (β + γ))) (cong (λ z → z - (β + γ)) s)))
    where
    back : ∀ a b → (a + b) - b ≡ a
    back = solve-∀
