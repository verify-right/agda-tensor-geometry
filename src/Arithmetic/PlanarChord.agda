{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem A.11(b).
-- https://hexagonmath.org/pdf/2612.04265v1#page=48
-- For weights j,k the step has mass 1/(j+k). Divide coordinates
-- only. The price inequality uses repeated addition in a monoid.
module Arithmetic.PlanarChord where

open import Arithmetic.ConvexSplit using (Point; diff; scale; add; split; Split; sum⁺)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as R
open import Data.Nat.Base as N using (ℕ; zero; suc; pred)
open import Data.Vec.Functional using (Vector)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong; cong₂)
import Algebra.Properties.CommutativeMonoid.Mult as Mult
open Mult R.+-0-commutativeMonoid renaming (_×_ to _·_) using (×-homo-+)

positive-sum : ∀ k {a} → 0ℚ ≤ a → 0ℚ ≤ k · a
positive-sum zero h = R.≤-refl
positive-sum (suc k) h = sum⁺ h (positive-sum k h)

private
  parts : ∀ n → Split 1ℚ (n · 1ℚ)
  parts n = split _ _ (R.nonNegative⁻¹ 1ℚ) (positive-sum n (R.nonNegative⁻¹ 1ℚ))

  times : ∀ n a → (n · 1ℚ) * a ≡ n · a
  times zero a = R.*-zeroˡ a
  times (suc n) a = E.trans (R.*-distribʳ-+ a 1ℚ (n · 1ℚ))
    (cong₂ _+_ (R.*-identityˡ a) (times n a))

unit : ℕ → ℚ
unit n = Split.u (parts (pred n))

whole : ∀ n → 1 N.≤ n → n · unit n ≡ 1ℚ
whole (suc n) _ = E.trans (E.sym (times (suc n) (unit (suc n)))) (Split.left-mass (parts n))

weights : ∀ j k → 1 N.≤ j N.+ k → let r = unit (j N.+ k) in (j · r) + (k · r) ≡ 1ℚ
weights j k h = E.trans (E.sym (×-homo-+ (unit (j N.+ k)) j k)) (whole _ h)

fraction : ℕ → ℕ → ℚ
fraction j k = k · unit (j N.+ k)

between : ℚ → Point → Point → Point
between r x y = add x (scale r (diff y x))

private
  start : ∀ a b → a + 0ℚ * b ≡ a
  start a b = E.trans (cong (a +_) (R.*-zeroˡ b)) (R.+-identityʳ a)

  advance : ∀ a b r s → (a + s * b) + r * b ≡ a + (r + s) * b
  advance a b r s = E.trans (R.+-assoc a (s * b) (r * b))
    (cong (a +_) (E.trans (R.+-comm (s * b) (r * b)) (E.sym (R.*-distribʳ-+ b r s))))

  finish : ∀ a b → a + 1ℚ * (b - a) ≡ b
  finish a b = E.trans (cong (a +_) (R.*-identityˡ (b - a)))
    (E.trans (R.+-comm a (b - a)) (E.trans (R.+-assoc b (Q.- a) a)
      (E.trans (cong (b +_) (R.+-inverseˡ a)) (R.+-identityʳ b))))

open import Algebra.Bundles using (CommutativeMonoid)
import Arithmetic.PlanarTranslation as Plane

module Prices {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≲_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≲ y)
  (chain : ∀ {x y z} → x ≲ y → y ≲ z → x ≲ z)
  (mono : ∀ {x y u v} → x ≲ y → u ≲ v → (x ∙ u) ≲ (y ∙ v))
  (cancel : ∀ x y d → (x ∙ d) ≲ (y ∙ d) → x ≲ y)
  {n} (f : Vector Point n → Carrier)
  (ext : ∀ x y → (∀ i → x i ≡ y i) → f x ≈ f y)
  (mid : ∀ x y z → (∀ i → add (y i) (y i) ≡ add (x i) (z i)) →
    (f y ∙ f y) ≲ (f x ∙ f z)) where

  open Plane M _≲_ ref chain mono cancel using (ray; module Convex)
  open Mult M using (_×_; ×-congʳ)

  rational : ∀ x y j k → 1 N.≤ j N.+ k →
    ((j N.+ k) × f (λ i → between (fraction j k) (x i) (y i))) ≲ ((j × f x) ∙ (k × f y))
  rational x y j k h = chain (ref (×-congʳ m (sym (ext _ _ (at k)))))
    (chain (Convex.chord f mid x v k j)
      (ref (∙-cong refl (×-congʳ k (ext _ y endpoint)))))
    where
    m = j N.+ k
    r = unit m
    d : Vector Point n
    d i = diff (y i) (x i)
    v : Vector Point n
    v i = scale r (d i)

    at : ∀ l i → ray x v l i ≡ between (l · r) (x i) (y i)
    at zero i = E.sym (cong₂ _,_ (start (proj₁ (x i)) (proj₁ (d i)))
      (start (proj₂ (x i)) (proj₂ (d i))))
    at (suc l) i = E.trans (cong (λ p → add p (v i)) (at l i))
      (cong₂ _,_ (advance (proj₁ (x i)) (proj₁ (d i)) r (l · r))
        (advance (proj₂ (x i)) (proj₂ (d i)) r (l · r)))

    endpoint : ∀ i → ray x v m i ≡ y i
    endpoint i = E.trans (at m i) (E.trans (cong (λ s → between s (x i) (y i)) (whole m h))
      (cong₂ _,_ (finish (proj₁ (x i)) (proj₁ (y i))) (finish (proj₂ (x i)) (proj₂ (y i)))))
