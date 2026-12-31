{-# OPTIONS --safe --without-K #-}
-- Midpoint quadrature is exact for |u-q| on a mesh split at q.
-- Its antiderivative (u-q)|u-q|/2 telescopes, so extra crossings do not
-- affect the value. No limit of subdivisions is taken.
module Arithmetic.CrossingIntegral where

open import Arithmetic.CrossingMesh
open import Arithmetic.EdgeCrossing using (sub-nonNeg)
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; ½; _+_; _-_; -_; _*_; _≤_; ∣_∣)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)

area-cong : ∀ {a b} (t : Mesh a b) {f g} → (∀ u → f u ≡ g u) → area t f ≡ area t g
area-cong {a} {b} (cell _) h = cong ((b - a) *_) (h (mid a b))
area-cong (join t u) h = cong₂ _+_ (area-cong t h) (area-cong u h)

area-add : ∀ {a b} (t : Mesh a b) f g → area t (λ u → f u + g u) ≡ area t f + area t g
area-add {a} {b} (cell _) f g = Q.*-distribˡ-+ (b - a) _ _
area-add (join t u) f g = trans (cong₂ _+_ (area-add t f g) (area-add u f g)) (exchange (area t f) (area t g) (area u f) (area u g))
  where
  exchange : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
  exchange = solve-∀

area-scale : ∀ {a b} (t : Mesh a b) k f → area t (λ u → k * f u) ≡ k * area t f
area-scale {a} {b} (cell _) k f = swap (b - a) k (f (mid a b))
  where
  swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap = solve-∀
area-scale (join t u) k f = trans (cong₂ _+_ (area-scale t k f) (area-scale u k f))
  (sym (Q.*-distribˡ-+ k _ _))

area-constant : ∀ {a b} (t : Mesh a b) k → area t (λ _ → k) ≡ (b - a) * k
area-constant (cell _) k = refl
area-constant (join {a} {b} {c} t u) k =
  trans (cong₂ _+_ (area-constant t k) (area-constant u k)) (merge a b c k)
  where
  merge : ∀ a b c k → (b - a) * k + (c - b) * k ≡ (c - a) * k
  merge = solve-∀

antiderivative : ℚ → ℚ → ℚ
antiderivative q u = ½ * ((u - q) * ∣ u - q ∣)

before : ∀ {u q} → u ≤ q → ∣ u - q ∣ ≡ - (u - q)
before {u} {q} h = trans (sym (Q.∣-p∣≡∣p∣ (u - q))) (Q.0≤p⇒∣p∣≡p
  (Q.≤-trans (sub-nonNeg h) (Q.≤-reflexive (neg u q))))
  where
  neg : ∀ u q → q - u ≡ - (u - q)
  neg = solve-∀

after : ∀ {q u} → q ≤ u → ∣ u - q ∣ ≡ u - q
after h = Q.0≤p⇒∣p∣≡p (sub-nonNeg h)

private
  up : ∀ a b q → (b - a) * (½ * (a + b) - q) ≡
    ½ * ((b - q) * (b - q)) - ½ * ((a - q) * (a - q))
  up = solve-∀

  down : ∀ a b q → (b - a) * (- (½ * (a + b) - q)) ≡
    ½ * ((b - q) * (- (b - q))) - ½ * ((a - q) * (- (a - q)))
  down = solve-∀

  replace : ∀ a b q x y → ∣ a - q ∣ ≡ x → ∣ b - q ∣ ≡ y →
    ½ * ((b - q) * y) - ½ * ((a - q) * x) ≡ antiderivative q b - antiderivative q a
  replace a b q ._ ._ refl refl = refl

  telescope : ∀ x y z → (y - x) + (z - y) ≡ z - x
  telescope = solve-∀

distance-area : ∀ {a b} (t : Mesh a b) q → Covers q t →
  area t (λ u → ∣ u - q ∣) ≡ antiderivative q b - antiderivative q a
distance-area {a} {b} (cell ab) q (inj₁ qa) =
  trans (cong ((b - a) *_) (after (Q.≤-trans qa (proj₁ (midpoint ab)))))
    (trans (up a b q) (replace a b q _ _ (after qa) (after (Q.≤-trans qa ab))))
distance-area {a} {b} (cell ab) q (inj₂ bq) =
  trans (cong ((b - a) *_) (before (Q.≤-trans (proj₂ (midpoint ab)) bq)))
    (trans (down a b q) (replace a b q _ _ (before (Q.≤-trans ab bq)) (before bq)))
distance-area (join {a} {b} {c} t u) q (l , r) =
  trans (cong₂ _+_ (distance-area t q l) (distance-area u q r)) (telescope (antiderivative q a) (antiderivative q b) (antiderivative q c))
