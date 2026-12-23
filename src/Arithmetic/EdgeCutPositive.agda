{-# OPTIONS --safe --without-K #-}
-- A supporting edge of a non-collinear list S ⊑ Z has a point of Z strictly on its inner side.
--
-- Let p ≠ q, orient p q ≥ 0 on S, S ⊆ conv Z and S non-collinear. Then some z ∈ Z has
-- orient p q z > 0. Otherwise orient p q ≤ 0 on Z, hence on conv Z (Arithmetic.HullHalfPlane.hull-left
-- for the reversed edge), so S lies on the line pq. Three points of S on one line through
-- p ≠ q have orientation 0 (`on-line-triple`), against non-collinearity.
--
-- `on-line-triple`. With u = q − p, X = b − a, Y = c − a and f = orient p q (linear part u₁r₂ − u₂r₁),
-- the identities
--   u₁ (X × Y) = X₁ f(Y) − Y₁ f(X),   u₂ (X × Y) = X₂ f(Y) − Y₂ f(X)
-- give u · (X × Y) = 0 when f(X) = f(Y) = 0; u ≠ 0 cancels one factor.
module Arithmetic.EdgeCutPositive where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.HullHalfPlane using (hull-left)
open import Arithmetic.Orientation using (orient; orient-swap)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarHullEdges using (Supports)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; all?)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; ≢-nonZero)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)

private
  sub-zero : ∀ x y → x - y ≡ 0ℚ → x ≡ y
  sub-zero x y h = trans (sym (go x y)) (trans (cong (_+ y) h) (Q.+-identityˡ y))
    where
    go : ∀ x y → (x - y) + y ≡ x
    go = solve-∀

  cancel : ∀ {u} c → (u ≡ 0ℚ → ⊥) → u * c ≡ 0ℚ → c ≡ 0ℚ
  cancel {u} c nz h = trans (sym (Q.*-identityˡ c))
    (trans (cong (_* c) (sym (Q.*-inverseˡ u {{≢-nonZero nz}})))
      (trans (Q.*-assoc ((1/ u) {{≢-nonZero nz}}) u c)
        (trans (cong (((1/ u) {{≢-nonZero nz}}) *_) h) (Q.*-zeroʳ ((1/ u) {{≢-nonZero nz}})))))

  -- u₁ (X × Y) and u₂ (X × Y) in terms of f(X) = u₁X₂ − u₂X₁ and f(Y).
  id₁ : ∀ u₁ u₂ X₁ X₂ Y₁ Y₂ →
    u₁ * (X₁ * Y₂ - X₂ * Y₁) ≡ X₁ * (u₁ * Y₂ - u₂ * Y₁) - Y₁ * (u₁ * X₂ - u₂ * X₁)
  id₁ = solve-∀

  id₂ : ∀ u₁ u₂ X₁ X₂ Y₁ Y₂ →
    u₂ * (X₁ * Y₂ - X₂ * Y₁) ≡ X₂ * (u₁ * Y₂ - u₂ * Y₁) - Y₂ * (u₁ * X₂ - u₂ * X₁)
  id₂ = solve-∀

  -- f is additive: f(b − a) = f(b) − f(a) for f(r) = u₁(r₂ − p₂) − u₂(r₁ − p₁).
  f-diff : ∀ u₁ u₂ p₁ p₂ a₁ a₂ b₁ b₂ →
    u₁ * (b₂ - a₂) - u₂ * (b₁ - a₁) ≡
    (u₁ * (b₂ - p₂) - u₂ * (b₁ - p₁)) - (u₁ * (a₂ - p₂) - u₂ * (a₁ - p₁))
  f-diff = solve-∀

  zero-diff : ∀ x y → x ≡ 0ℚ → y ≡ 0ℚ → x - y ≡ 0ℚ
  zero-diff x y hx hy = trans (cong₂ _-_ hx hy) (Q.+-inverseʳ 0ℚ)

-- Three points on a line through p ≠ q have orientation 0.
on-line-triple : ∀ p q a b c → (p ≡ q → ⊥) →
  orient p q a ≡ 0ℚ → orient p q b ≡ 0ℚ → orient p q c ≡ 0ℚ → orient a b c ≡ 0ℚ
on-line-triple (p₁ , p₂) (q₁ , q₂) (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) ne fa fb fc = result
  where
  u₁ u₂ : ℚ
  u₁ = q₁ - p₁
  u₂ = q₂ - p₂
  fX : u₁ * (b₂ - a₂) - u₂ * (b₁ - a₁) ≡ 0ℚ
  fX = trans (f-diff u₁ u₂ p₁ p₂ a₁ a₂ b₁ b₂) (zero-diff _ _ fb fa)
  fY : u₁ * (c₂ - a₂) - u₂ * (c₁ - a₁) ≡ 0ℚ
  fY = trans (f-diff u₁ u₂ p₁ p₂ a₁ a₂ c₁ c₂) (zero-diff _ _ fc fa)
  X₁ = b₁ - a₁
  X₂ = b₂ - a₂
  Y₁ = c₁ - a₁
  Y₂ = c₂ - a₂
  cr : ℚ
  cr = X₁ * Y₂ - X₂ * Y₁
  k₁ : u₁ * cr ≡ 0ℚ
  k₁ = trans (id₁ u₁ u₂ X₁ X₂ Y₁ Y₂) (trans (cong₂ _-_ (trans (cong (X₁ *_) fY) (Q.*-zeroʳ X₁)) (trans (cong (Y₁ *_) fX) (Q.*-zeroʳ Y₁))) (Q.+-inverseʳ 0ℚ))
  k₂ : u₂ * cr ≡ 0ℚ
  k₂ = trans (id₂ u₁ u₂ X₁ X₂ Y₁ Y₂) (trans (cong₂ _-_ (trans (cong (X₂ *_) fY) (Q.*-zeroʳ X₂)) (trans (cong (Y₂ *_) fX) (Q.*-zeroʳ Y₂))) (Q.+-inverseʳ 0ℚ))
  result : cr ≡ 0ℚ
  result = pick (u₁ Q.≟ 0ℚ) (u₂ Q.≟ 0ℚ)
    where
    pick : Dec (u₁ ≡ 0ℚ) → Dec (u₂ ≡ 0ℚ) → cr ≡ 0ℚ
    pick (no n) _ = cancel cr n k₁
    pick (yes _) (no n) = cancel cr n k₂
    pick (yes z₁) (yes z₂) = ⊥-elim (ne (cong₂ _,_ (sym (sub-zero q₁ p₁ z₁)) (sym (sub-zero q₂ p₂ z₂))))

private
  neg≥0 : ∀ {x} → x ≤ 0ℚ → 0ℚ ≤ - x
  neg≥0 {x} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ x)))
    (Q.≤-trans (Q.+-monoˡ-≤ (- x) h) (Q.≤-reflexive (Q.+-identityˡ (- x))))

  neg≤0 : ∀ {x} → 0ℚ ≤ - x → x ≤ 0ℚ
  neg≤0 {x} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ x)))
    (Q.≤-trans (Q.+-monoʳ-≤ x h) (Q.≤-reflexive (Q.+-inverseʳ x)))

-- Main lemma.
positive-point : ∀ {S Z p q} → NonCollinear S → Supports S p q → (p ≡ q → ⊥) →
  (∀ {s} → s ∈ S → InHull Z s) → (∀ {z} → z ∈ Z → orient p q z ≤ 0ℚ) → ⊥
positive-point {S} {Z} {p} {q} (a , b , c , a∈ , b∈ , c∈ , nz) sup ne sZ neg =
  nz (on-line-triple p q a b c ne (on a∈) (on b∈) (on c∈))
  where
  rev : ∀ {z} → z ∈ Z → 0ℚ ≤ orient q p z
  rev {z} m = subst (0ℚ ≤_) (sym (orient-swap p q z)) (neg≥0 (neg m))
  on : ∀ {s} → s ∈ S → orient p q s ≡ 0ℚ
  on {s} m = Q.≤-antisym (neg≤0 (subst (0ℚ ≤_) (orient-swap p q s) (hull-left q p rev (sZ m)))) (sup m)
