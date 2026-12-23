{-# OPTIONS --safe --without-K #-}
-- Order lemmas on ℚ about squares and products of nonnegative numbers.
-- They are the comparison steps of Arithmetic.RadicalOrder, where the sign
-- of a + b√d is decided from comparisons of a² and d b².
module Arithmetic.RationalSquareOrder where

open import Arithmetic.EuclidLength using (sqrt-monotone)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; -_; _≤_; _<_; NonNegative; nonNegative; Positive; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

nn : ∀ {a} → 0ℚ ≤ a → NonNegative a
nn h = nonNegative h

mul⁺ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul⁺ {a} {b} ha hb = Q.nonNegative⁻¹ (a * b)
  {{Q.nonNeg*nonNeg⇒nonNeg a {{nn ha}} b {{nn hb}}}}

add⁺ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
add⁺ ha hb = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ ha hb)

-- p ≤ P and q ≤ Q with 0 ≤ p, 0 ≤ q give p q ≤ P Q.
mul-mono : ∀ {p P q Q} → 0ℚ ≤ p → 0ℚ ≤ q → p ≤ P → q ≤ Q → p * q ≤ P * Q
mul-mono {p} {P} {q} {Q} hp hq pP qQ =
  Q.≤-trans (Q.*-monoʳ-≤-nonNeg q {{nn hq}} pP)
            (Q.*-monoˡ-≤-nonNeg P {{nn (Q.≤-trans hp pP)}} qQ)

-- 0 ≤ v ≤ u gives v² ≤ u².
sq-le : ∀ {u v} → 0ℚ ≤ v → v ≤ u → v * v ≤ u * u
sq-le hv vu = mul-mono hv hv vu vu

-- 0 ≤ u < v gives u² < v².
sq-lt : ∀ {u v} → 0ℚ ≤ u → u < v → u * u < v * v
sq-lt {u} {v} hu u<v = Q.≤-<-trans (Q.*-monoˡ-≤-nonNeg u {{nn hu}} (Q.<⇒≤ u<v))
  (Q.*-monoˡ-<-pos v {{positive (Q.≤-<-trans hu u<v)}} u<v)

-- If 0 ≤ u, 0 ≤ v and u² < v² then u < v.
sqrt-strict : ∀ {u v} → 0ℚ ≤ u → 0ℚ ≤ v → u * u < v * v → u < v
sqrt-strict {u} {v} hu hv h with Q.<-cmp u v
... | tri< u<v _ _ = u<v
... | tri≈ _ refl _ = ⊥-elim (Q.<-irrefl refl h)
... | tri> _ _ v<u = ⊥-elim (Q.<-asym h (sq-lt hv v<u))

sq-neg : ∀ p → (- p) * (- p) ≡ p * p
sq-neg = solve-∀

-- p ≤ q ≤ 0 gives q² ≤ p².
sq-anti : ∀ {p q} → q ≤ 0ℚ → p ≤ q → q * q ≤ p * p
sq-anti {p} {q} q≤0 p≤q = Q.≤-trans (Q.≤-reflexive (sym (sq-neg q)))
  (Q.≤-trans (sq-le {u = - p} {v = - q} (neg⁺ q≤0) (Q.neg-antimono-≤ p≤q)) (Q.≤-reflexive (sq-neg p)))
  where
  neg⁺ : ∀ {q} → q ≤ 0ℚ → 0ℚ ≤ - q
  neg⁺ h = Q.neg-antimono-≤ h

square≥0 : ∀ p → 0ℚ ≤ p * p
square≥0 p with Q.≤-total 0ℚ p
... | inj₁ h = mul⁺ h h
... | inj₂ h = Q.≤-trans (mul⁺ (neg⁺ h) (neg⁺ h)) (Q.≤-reflexive (sq-neg p))
  where
  neg⁺ : ∀ {q} → q ≤ 0ℚ → 0ℚ ≤ - q
  neg⁺ h = Q.neg-antimono-≤ h
