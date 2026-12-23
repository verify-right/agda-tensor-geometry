{-# OPTIONS --safe --without-K #-}
-- Cauchy–Schwarz in the rational plane, with its equality case.
--
-- Lagrange's identity (Arithmetic.EuclidLength.lagrange)
--
--   ‖v‖²‖w‖² − (v·w)² = (cross v w)²
--
-- gives, without square roots,
--
--   (v·w)² ≤ ‖v‖²‖w‖²,   with equality iff cross v w = 0.
--
-- With length witnesses (`IsLength`), equality v·w = ‖v‖‖w‖ holds iff v, w
-- are parallel and point the same way (cross = 0 and v·w ≥ 0).
-- Reference: Wikipedia, "Cauchy–Schwarz inequality", equality case;
-- Lagrange's identity.
module Arithmetic.CauchySchwarz where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidLength using (norm²; dot; lagrange; IsLength; dot-le; sqrt-unique)
open import Arithmetic.EuclidNewton using (square-nonneg)
open import Arithmetic.ProjectionChain using (cross)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_; positive; negative; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- A rational whose square vanishes is zero.
square-zero : ∀ c → c * c ≡ 0ℚ → c ≡ 0ℚ
square-zero c h with Q.<-cmp c 0ℚ
... | tri≈ _ eq _ = eq
... | tri< c<0 _ _ = ⊥-elim (Q.<-irrefl (sym h)
      (Q.positive⁻¹ (c * c) {{Q.neg*neg⇒pos c {{negative c<0}} c {{negative c<0}}}}))
... | tri> _ _ 0<c = ⊥-elim (Q.<-irrefl (sym h)
      (Q.positive⁻¹ (c * c) {{Q.pos*pos⇒pos c {{positive 0<c}} c {{positive 0<c}}}}))

-- Lagrange's identity stated with `cross`.
lagrange′ : ∀ v w → norm² v * norm² w - dot v w * dot v w ≡ cross v w * cross v w
lagrange′ (x₁ , y₁) (x₂ , y₂) = go x₁ y₁ x₂ y₂
  where
  go : ∀ x₁ y₁ x₂ y₂ →
    (x₁ * x₁ + y₁ * y₁) * (x₂ * x₂ + y₂ * y₂) - (x₁ * x₂ + y₁ * y₂) * (x₁ * x₂ + y₁ * y₂)
    ≡ (x₁ * y₂ - y₁ * x₂) * (x₁ * y₂ - y₁ * x₂)
  go = solve-∀

-- Cauchy–Schwarz without roots.
cs-sq : ∀ v w → dot v w * dot v w ≤ norm² v * norm² w
cs-sq v w =
  Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ D)))
    (Q.≤-trans (Q.+-monoʳ-≤ D (square-nonneg (cross v w)))
      (Q.≤-reflexive (trans (cong (D +_) (sym (lagrange′ v w))) (plusminus D N))))
  where
  D = dot v w * dot v w
  N = norm² v * norm² w
  plusminus : ∀ x y → x + (y - x) ≡ y
  plusminus = solve-∀

-- Equality case: (v·w)² = ‖v‖²‖w‖² iff v, w are parallel.
cs-eq⇒parallel : ∀ v w → dot v w * dot v w ≡ norm² v * norm² w → cross v w ≡ 0ℚ
cs-eq⇒parallel (x₁ , y₁) (x₂ , y₂) eq = square-zero _
  (trans (sym (lagrange′ (x₁ , y₁) (x₂ , y₂)))
    (trans (cong (λ t → norm² (x₁ , y₁) * norm² (x₂ , y₂) - t) eq)
      (Q.+-inverseʳ (norm² (x₁ , y₁) * norm² (x₂ , y₂)))))

parallel⇒cs-eq : ∀ v w → cross v w ≡ 0ℚ → dot v w * dot v w ≡ norm² v * norm² w
parallel⇒cs-eq (x₁ , y₁) (x₂ , y₂) par = trans (sym (undo N D)) (trans (cong (N -_) step) (minus0 N))
  where
  N = norm² (x₁ , y₁) * norm² (x₂ , y₂)
  D = dot (x₁ , y₁) (x₂ , y₂) * dot (x₁ , y₁) (x₂ , y₂)
  undo : ∀ N D → N - (N - D) ≡ D
  undo = solve-∀
  minus0 : ∀ N → N - 0ℚ ≡ N
  minus0 = solve-∀
  step : N - D ≡ 0ℚ
  step = trans (lagrange′ (x₁ , y₁) (x₂ , y₂)) (trans (cong₂ _*_ par par) (Q.*-zeroʳ 0ℚ))
-- Equality with length witnesses.
eq-length⇒parallel : ∀ {v w a b} → IsLength v a → IsLength w b →
  dot v w ≡ a * b → cross v w ≡ 0ℚ
eq-length⇒parallel {v} {w} {a} {b} A B eq = cs-eq⇒parallel v w
  (trans (cong₂ _*_ eq eq) (trans (swap a b) (cong₂ _*_ (IsLength.square A) (IsLength.square B))))
  where
  swap : ∀ a b → (a * b) * (a * b) ≡ (a * a) * (b * b)
  swap = solve-∀

parallel⇒eq-length : ∀ {v w a b} → IsLength v a → IsLength w b →
  cross v w ≡ 0ℚ → 0ℚ ≤ dot v w → dot v w ≡ a * b
parallel⇒eq-length {v} {w} {a} {b} A B par 0≤d = sqrt-unique 0≤d
  (Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative (IsLength.nonneg A)}} b {{nonNegative (IsLength.nonneg B)}}}})
  (trans (parallel⇒cs-eq v w par)
    (trans (sym (cong₂ _*_ (IsLength.square A) (IsLength.square B))) (sym (swap a b))))
  where
  swap : ∀ a b → (a * b) * (a * b) ≡ (a * a) * (b * b)
  swap = solve-∀
