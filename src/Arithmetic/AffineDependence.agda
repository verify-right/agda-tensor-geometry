{-# OPTIONS --safe --without-K #-}
-- Affine dependence of three collinear or four planar points.
--
-- `Dep3 p q r`: coefficients a, b, c, not all zero, with a + b + c = 0 and
-- a p + b q + c r = 0.  `Dep4` is the same for four points.
--
--   * Three collinear points are dependent (one lies on the segment of the
--     other two, Arithmetic.CollinearBetween).
--   * Four points of the plane are always dependent, with cofactors of the
--     3 × 4 matrix of homogeneous coordinates (1, x, y):
--       a = [q r s], b = −[p r s], c = [p q s], d = −[p q r],
--     where [x y z] is `orient`.  The vector is nonzero as soon as
--     [p q r] ≠ 0; otherwise p, q, r are collinear and `dep3` applies.
--
-- The sums are written as in a list ending in 0, to match the weighted
-- lists of Arithmetic.PlanarHull.
module Arithmetic.AffineDependence where

open import Arithmetic.CollinearBetween using (collinear-between)
open import Arithmetic.ConvexSplit using (Point; add; scale; diff)
open import Arithmetic.Orientation
open import Arithmetic.Segment using (Seg)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable using (yes; no)

_≢_ : ℚ → ℚ → Set
x ≢ y = ¬ (x ≡ y)

Dep3 : Point → Point → Point → Set
Dep3 p q r = Σ ℚ λ a → Σ ℚ λ b → Σ ℚ λ c →
  a + (b + (c + 0ℚ)) ≡ 0ℚ
  × add (scale a p) (add (scale b q) (add (scale c r) (0ℚ , 0ℚ))) ≡ (0ℚ , 0ℚ)
  × (a ≢ 0ℚ ⊎ b ≢ 0ℚ ⊎ c ≢ 0ℚ)

Dep4 : Point → Point → Point → Point → Set
Dep4 p q r s = Σ ℚ λ a → Σ ℚ λ b → Σ ℚ λ c → Σ ℚ λ d →
  a + (b + (c + (d + 0ℚ))) ≡ 0ℚ
  × add (scale a p) (add (scale b q) (add (scale c r) (add (scale d s) (0ℚ , 0ℚ)))) ≡ (0ℚ , 0ℚ)
  × (a ≢ 0ℚ ⊎ b ≢ 0ℚ ⊎ c ≢ 0ℚ ⊎ d ≢ 0ℚ)

private
  -1≢0 : (- 1ℚ) ≢ 0ℚ
  -1≢0 ()

  -- x = y + t (z − y)
  c₁ : ∀ t x y z → x ≡ y + t * (z - y) → - 1ℚ * x + ((1ℚ - t) * y + (t * z + 0ℚ)) ≡ 0ℚ
  c₁ t x y z e = trans (cong (λ u → - 1ℚ * u + ((1ℚ - t) * y + (t * z + 0ℚ))) e) (go t y z)
    where
    go : ∀ t y z → - 1ℚ * (y + t * (z - y)) + ((1ℚ - t) * y + (t * z + 0ℚ)) ≡ 0ℚ
    go = solve-∀

  c₂ : ∀ t x y z → y ≡ z + t * (x - z) → t * x + (- 1ℚ * y + ((1ℚ - t) * z + 0ℚ)) ≡ 0ℚ
  c₂ t x y z e = trans (cong (λ u → t * x + (- 1ℚ * u + ((1ℚ - t) * z + 0ℚ))) e) (go t x z)
    where
    go : ∀ t x z → t * x + (- 1ℚ * (z + t * (x - z)) + ((1ℚ - t) * z + 0ℚ)) ≡ 0ℚ
    go = solve-∀

  c₃ : ∀ t x y z → z ≡ x + t * (y - x) → (1ℚ - t) * x + (t * y + (- 1ℚ * z + 0ℚ)) ≡ 0ℚ
  c₃ t x y z e = trans (cong (λ u → (1ℚ - t) * x + (t * y + (- 1ℚ * u + 0ℚ))) e) (go t x y)
    where
    go : ∀ t x y → (1ℚ - t) * x + (t * y + (- 1ℚ * (x + t * (y - x)) + 0ℚ)) ≡ 0ℚ
    go = solve-∀

  sum₁ : ∀ t → - 1ℚ + ((1ℚ - t) + (t + 0ℚ)) ≡ 0ℚ
  sum₁ = solve-∀
  sum₂ : ∀ t → t + (- 1ℚ + ((1ℚ - t) + 0ℚ)) ≡ 0ℚ
  sum₂ = solve-∀
  sum₃ : ∀ t → (1ℚ - t) + (t + (- 1ℚ + 0ℚ)) ≡ 0ℚ
  sum₃ = solve-∀

-- Three collinear points are affinely dependent.
dep3 : ∀ p q r → orient p q r ≡ 0ℚ → Dep3 p q r
dep3 p@(p₁ , p₂) q@(q₁ , q₂) r@(r₁ , r₂) col with collinear-between p q r col
... | inj₁ (t , _ , _ , e) =
  - 1ℚ , 1ℚ - t , t , sum₁ t ,
  cong₂ _,_ (c₁ t p₁ q₁ r₁ (cong proj₁ e)) (c₁ t p₂ q₂ r₂ (cong proj₂ e)) , inj₁ -1≢0
... | inj₂ (inj₁ (t , _ , _ , e)) =
  t , - 1ℚ , 1ℚ - t , sum₂ t ,
  cong₂ _,_ (c₂ t p₁ q₁ r₁ (cong proj₁ e)) (c₂ t p₂ q₂ r₂ (cong proj₂ e)) , inj₂ (inj₁ -1≢0)
... | inj₂ (inj₂ (t , _ , _ , e)) =
  1ℚ - t , t , - 1ℚ , sum₃ t ,
  cong₂ _,_ (c₃ t p₁ q₁ r₁ (cong proj₁ e)) (c₃ t p₂ q₂ r₂ (cong proj₂ e)) , inj₂ (inj₂ -1≢0)

-- Pad with a zero coefficient.
dep3→4 : ∀ {p q r} s → Dep3 p q r → Dep4 p q r s
dep3→4 {p₁ , p₂} {q₁ , q₂} {r₁ , r₂} (s₁ , s₂) (a , b , c , sm , cm , nz) =
  a , b , c , 0ℚ ,
  trans (sumPad a b c) sm ,
  cong₂ _,_ (trans (padX a b c p₁ q₁ r₁ s₁) (cong proj₁ cm)) (trans (padX a b c p₂ q₂ r₂ s₂) (cong proj₂ cm)) ,
  pad nz
  where
  sumPad : ∀ a b c → a + (b + (c + (0ℚ + 0ℚ))) ≡ a + (b + (c + 0ℚ))
  sumPad = solve-∀
  padX : ∀ a b c p q r s → a * p + (b * q + (c * r + (0ℚ * s + 0ℚ))) ≡ a * p + (b * q + (c * r + 0ℚ))
  padX = solve-∀
  pad : ∀ {a b c} → (a ≢ 0ℚ ⊎ b ≢ 0ℚ ⊎ c ≢ 0ℚ) → (a ≢ 0ℚ ⊎ b ≢ 0ℚ ⊎ c ≢ 0ℚ ⊎ 0ℚ ≢ 0ℚ)
  pad (inj₁ x) = inj₁ x
  pad (inj₂ (inj₁ x)) = inj₂ (inj₁ x)
  pad (inj₂ (inj₂ x)) = inj₂ (inj₂ (inj₁ x))

private
  idl : ∀ u₁ u₂ v₁ v₂ w₁ w₂ →
    (- ((v₁ * w₂) - (v₂ * w₁))) * u₁ + (((u₁ * w₂) - (u₂ * w₁)) * v₁ + ((- ((u₁ * v₂) - (u₂ * v₁))) * w₁ + 0ℚ)) ≡ 0ℚ
  idl = solve-∀
  idl₂ : ∀ u₁ u₂ v₁ v₂ w₁ w₂ →
    (- ((v₁ * w₂) - (v₂ * w₁))) * u₂ + (((u₁ * w₂) - (u₂ * w₁)) * v₂ + ((- ((u₁ * v₂) - (u₂ * v₁))) * w₂ + 0ℚ)) ≡ 0ℚ
  idl₂ = solve-∀

-- The cofactor vector.
cofactor : ∀ p q r s → Σ ℚ λ a → Σ ℚ λ b → Σ ℚ λ c → Σ ℚ λ d →
  a + (b + (c + (d + 0ℚ))) ≡ 0ℚ
  × add (scale a p) (add (scale b q) (add (scale c r) (add (scale d s) (0ℚ , 0ℚ)))) ≡ (0ℚ , 0ℚ)
  × d ≡ - orient p q r
cofactor (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) (s₁ , s₂) =
  a , b , c , d , sm , cong₂ _,_ (co₁ p₁ q₁ r₁ s₁ id₁) (co₁ p₂ q₂ r₂ s₂ id₂) , refl
  where
  a = orient (q₁ , q₂) (r₁ , r₂) (s₁ , s₂)
  b = - orient (p₁ , p₂) (r₁ , r₂) (s₁ , s₂)
  c = orient (p₁ , p₂) (q₁ , q₂) (s₁ , s₂)
  d = - orient (p₁ , p₂) (q₁ , q₂) (r₁ , r₂)

  oq : ∀ p₁ p₂ q₁ q₂ r₁ r₂ s₁ s₂ →
    ((r₁ - q₁) * (s₂ - q₂)) - ((r₂ - q₂) * (s₁ - q₁))
    ≡ (((((r₁ - p₁) * (s₂ - p₂)) - ((r₂ - p₂) * (s₁ - p₁)))) - ((((q₁ - p₁) * (s₂ - p₂)) - ((q₂ - p₂) * (s₁ - p₁))))) + ((((q₁ - p₁) * (r₂ - p₂)) - ((q₂ - p₂) * (r₁ - p₁))))
  oq = solve-∀
  sm′ : ∀ p₁ p₂ q₁ q₂ r₁ r₂ s₁ s₂ →
    ((((((r₁ - p₁) * (s₂ - p₂)) - ((r₂ - p₂) * (s₁ - p₁)))) - ((((q₁ - p₁) * (s₂ - p₂)) - ((q₂ - p₂) * (s₁ - p₁))))) + ((((q₁ - p₁) * (r₂ - p₂)) - ((q₂ - p₂) * (r₁ - p₁))))) + ((- ((((r₁ - p₁) * (s₂ - p₂)) - ((r₂ - p₂) * (s₁ - p₁))))) + (((((q₁ - p₁) * (s₂ - p₂)) - ((q₂ - p₂) * (s₁ - p₁)))) + ((- ((((q₁ - p₁) * (r₂ - p₂)) - ((q₂ - p₂) * (r₁ - p₁))))) + 0ℚ))) ≡ 0ℚ
  sm′ = solve-∀
  sm : a + (b + (c + (d + 0ℚ))) ≡ 0ℚ
  sm = trans (cong (λ z → z + (b + (c + (d + 0ℚ)))) (oq p₁ p₂ q₁ q₂ r₁ r₂ s₁ s₂)) (sm′ p₁ p₂ q₁ q₂ r₁ r₂ s₁ s₂)

  lin : ∀ a b c d p q r s → a * p + (b * q + (c * r + (d * s + 0ℚ)))
    ≡ (a + (b + (c + (d + 0ℚ)))) * p + (b * (q - p) + (c * (r - p) + (d * (s - p) + 0ℚ)))
  lin = solve-∀
  z0 : ∀ x y → 0ℚ * x + y ≡ y
  z0 = solve-∀
  id₁ : (- ((((r₁ - p₁) * (s₂ - p₂)) - ((r₂ - p₂) * (s₁ - p₁))))) * (q₁ - p₁) + (((((q₁ - p₁) * (s₂ - p₂)) - ((q₂ - p₂) * (s₁ - p₁)))) * (r₁ - p₁) + ((- ((((q₁ - p₁) * (r₂ - p₂)) - ((q₂ - p₂) * (r₁ - p₁))))) * (s₁ - p₁) + 0ℚ)) ≡ 0ℚ
  id₁ = idl (q₁ - p₁) (q₂ - p₂) (r₁ - p₁) (r₂ - p₂) (s₁ - p₁) (s₂ - p₂)
  id₂ : (- ((((r₁ - p₁) * (s₂ - p₂)) - ((r₂ - p₂) * (s₁ - p₁))))) * (q₂ - p₂) + (((((q₁ - p₁) * (s₂ - p₂)) - ((q₂ - p₂) * (s₁ - p₁)))) * (r₂ - p₂) + ((- ((((q₁ - p₁) * (r₂ - p₂)) - ((q₂ - p₂) * (r₁ - p₁))))) * (s₂ - p₂) + 0ℚ)) ≡ 0ℚ
  id₂ = idl₂ (q₁ - p₁) (q₂ - p₂) (r₁ - p₁) (r₂ - p₂) (s₁ - p₁) (s₂ - p₂)

  co₁ : ∀ p q r s → (b * (q - p) + (c * (r - p) + (d * (s - p) + 0ℚ))) ≡ 0ℚ →
    a * p + (b * q + (c * r + (d * s + 0ℚ))) ≡ 0ℚ
  co₁ p q r s h = trans (lin a b c d p q r s) (trans (cong (λ z → z * p + (b * (q - p) + (c * (r - p) + (d * (s - p) + 0ℚ)))) sm) (trans (z0 p _) h))

private
  neg≢0 : ∀ {x} → x ≢ 0ℚ → (- x) ≢ 0ℚ
  neg≢0 {x} h e = h (trans (sym (inv x)) (cong -_ e))
    where
    inv : ∀ x → - (- x) ≡ x
    inv = solve-∀

dep4-nondeg : ∀ p q r s → orient p q r ≢ 0ℚ → Dep4 p q r s
dep4-nondeg p q r s nz = go (cofactor p q r s)
  where
  go : (Σ ℚ λ a → Σ ℚ λ b → Σ ℚ λ c → Σ ℚ λ d →
    a + (b + (c + (d + 0ℚ))) ≡ 0ℚ
    × add (scale a p) (add (scale b q) (add (scale c r) (add (scale d s) (0ℚ , 0ℚ)))) ≡ (0ℚ , 0ℚ)
    × d ≡ - orient p q r) → Dep4 p q r s
  go (a , b , c , d , sm , cm , e) =
    a , b , c , d , sm , cm , inj₂ (inj₂ (inj₂ (λ z → neg≢0 nz (trans (sym e) z))))

-- Four points of the plane are affinely dependent.
dep4 : ∀ p q r s → Dep4 p q r s
dep4 p q r s with orient p q r Q.≟ 0ℚ
... | yes col = dep3→4 s (dep3 p q r col)
... | no nz = dep4-nondeg p q r s nz
