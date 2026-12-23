{-# OPTIONS --safe --without-K #-}
-- Rational norm-ratio comparisons for the slicing estimates (NRM-1).
--
--   sq-le-iff        a ≤ b  ⇔  a² ≤ b²                        (a, b ≥ 0)
--   scaled-sq-iff    s·a ≤ b ⇔ (s²)·a² ≤ b²                   (s, a, b ≥ 0)
--                    with s² = 8 this is  √8·‖P‖ ≤ |w|·‖Q‖ ⇔ 8‖P‖² ≤ w²‖Q‖²;
--                    s is a free nonnegative number, so the square root of 8
--                    is never constructed.
--   sqrt-below       0 ≤ x, x² ≤ 2 ⇒ x < 10/7, hence 2 − x > 4/7
--   log-convexity    h(x)² = f(x)g(x) pointwise ⇒ (Σh²)² ≤ (Σf²)(Σg²),
--                    i.e. ‖h‖² ≤ ‖f‖‖g‖, by Cauchy–Schwarz on the cube.
module Arithmetic.CubeNormRatio where

open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Data.Unit.Base using (tt)
open import Arithmetic.CubeSums using (sumV-cong)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _-_; _/_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Arithmetic.EuclidLength using (sqrt-monotone)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeCauchySchwarz using (Σcube; cube-cauchy-schwarz)

sq-mono : ∀ {a b} → 0ℚ ≤ a → a ≤ b → a * a ≤ b * b
sq-mono {a} {b} 0≤a a≤b =
  QP.≤-trans (QP.*-monoʳ-≤-nonNeg a {{nonNegative 0≤a}} a≤b)
             (QP.*-monoˡ-≤-nonNeg b {{nonNegative (QP.≤-trans 0≤a a≤b)}} a≤b)

sq-le-iff : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → (a ≤ b → a * a ≤ b * b) × (a * a ≤ b * b → a ≤ b)
sq-le-iff 0≤a 0≤b = sq-mono 0≤a , sqrt-monotone 0≤a 0≤b

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} 0≤a 0≤b = QP.nonNegative⁻¹ (a * b) {{QP.nonNeg*nonNeg⇒nonNeg a {{nonNegative 0≤a}} b {{nonNegative 0≤b}}}}

  sq-prod : ∀ s a → (s * a) * (s * a) ≡ (s * s) * (a * a)
  sq-prod = solve-∀

scaled-sq-iff : ∀ {s a b} → 0ℚ ≤ s → 0ℚ ≤ a → 0ℚ ≤ b →
  (s * a ≤ b → (s * s) * (a * a) ≤ b * b) × ((s * s) * (a * a) ≤ b * b → s * a ≤ b)
scaled-sq-iff {s} {a} {b} 0≤s 0≤a 0≤b =
  (λ h → subst₂ _≤_ (sq-prod s a) refl (sq-mono (nn* 0≤s 0≤a) h)) ,
  (λ h → sqrt-monotone (nn* 0≤s 0≤a) 0≤b (subst₂ _≤_ (sym (sq-prod s a)) refl h))

10/7 : ℚ
10/7 = + 10 / 7

4/7 : ℚ
4/7 = + 4 / 7

2<c² : 1ℚ + 1ℚ < 10/7 * 10/7
2<c² = toWitness {a? = (1ℚ + 1ℚ) QP.<? (10/7 * 10/7)} tt

-- A nonnegative x with x² ≤ 2 is below 10/7 (√2 ≈ 1.4142 < 1.4286).
sqrt-below : ∀ {x} → x * x ≤ 1ℚ + 1ℚ → x < 10/7
sqrt-below {x} sq with QP.<-cmp x 10/7
... | tri< x<c _ _ = x<c
... | tri≈ _ x≡c _ = ⊥-elim (QP.<-irrefl refl (QP.<-≤-trans 2<c² (QP.≤-trans (QP.≤-reflexive (sym (cong₂ _*_ x≡c x≡c))) sq)))
... | tri> _ _ c<x = ⊥-elim (QP.<-irrefl refl (QP.<-≤-trans 2<c² (QP.≤-trans (sq-mono (QP.nonNegative⁻¹ 10/7) (QP.<⇒≤ c<x)) sq)))

-- 2 − x > 4/7.
two-minus-sqrt : ∀ {x} → x * x ≤ 1ℚ + 1ℚ → 4/7 < (1ℚ + 1ℚ) - x
two-minus-sqrt {x} sq = QP.+-monoʳ-< (1ℚ + 1ℚ) (QP.neg-antimono-< (sqrt-below {x} sq))

-- h(x)² = f(x)g(x) at every point gives ‖h‖² ≤ ‖f‖‖g‖ (squared form).
log-convexity : ∀ {n} (h f g : Cube n → ℚ) → (∀ x → h x * h x ≡ f x * g x) →
  Σcube (λ x → h x * h x) * Σcube (λ x → h x * h x) ≤ Σcube (λ x → f x * f x) * Σcube (λ x → g x * g x)
log-convexity {n} h f g eq = subst₂ _≤_ (cong₂ _*_ (sym s) (sym s)) refl (cube-cauchy-schwarz f g)
  where s = sumV-cong {n} eq
