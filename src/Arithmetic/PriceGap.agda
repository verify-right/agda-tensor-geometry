{-# OPTIONS --safe --without-K #-}
-- The abstract price-gap lemma, independent of any Euclidean saving formula.
--
-- Hypotheses only; no model of either record is constructed or assumed to exist.
--
-- `Price`: a monotone, direct-sum-subadditive ℚ-valued price φ on a type T
-- with a restriction preorder ≼ and a sum ⊕.
-- `Exp`:   a stand-in for x ↦ 2^x on ℚ, stated by its laws only:
--          E(x+y) = E x · E y, E 1 = 2, and E reflects ≤.
--
-- Signatures (ε = E):
--   price-gap : E (c*L) ≤ φ target → target ≼ a ⊕ b →
--               φ a ≤ E (c*(L − g)) → φ b ≤ E (c*(L − g)) → c*g ≤ 1ℚ
--   threshold : 0 < t+u → g*(t+u) ≡ N → (price-gap premises) →
--               c*N ≤ t+u
-- Here N stands for n(a−ρ)², so g = N/(t+u). The premise t+u > 0 excludes the
-- degenerate case t+u = 0. Whether a−ρ > 0 and how L, g are rounded to
-- exponents of integer dimensions are left to the caller: g and N are
-- arbitrary rationals, so a rounded gap g′ ≤ g is passed by choosing g := g′.
-- The Euclidean saving that supplies g is not proved here; spectral
-- existence and unconditional sharpness remain open.
module Arithmetic.PriceGap where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)

record Price : Set₁ where
  field
    T    : Set
    _≼_  : T → T → Set          -- restriction
    _⊕_  : T → T → T            -- direct sum
    φ    : T → ℚ
    mono   : ∀ {x y} → x ≼ y → φ x ≤ φ y
    subadd : ∀ x y → φ (x ⊕ y) ≤ φ x + φ y

record Exp : Set where
  field
    E         : ℚ → ℚ
    E-add     : ∀ x y → E (x + y) ≡ E x * E y
    E-one     : E 1ℚ ≡ 1ℚ + 1ℚ
    E-reflects : ∀ {x y} → E x ≤ E y → x ≤ y

module _ (P : Price) (X : Exp) where
  open Price P
  open Exp X

  price-gap : ∀ (c L g : ℚ) {target a b : T} →
    E (c * L) ≤ φ target → target ≼ (a ⊕ b) →
    φ a ≤ E (c * (L - g)) → φ b ≤ E (c * (L - g)) →
    c * g ≤ 1ℚ
  price-gap c L g {target} {a} {b} lo r ha hb = final
    where
      step : E (c * L) ≤ E (c * (L - g)) + E (c * (L - g))
      step = Q.≤-trans lo (Q.≤-trans (mono r)
               (Q.≤-trans (subadd a b) (Q.+-mono-≤ ha hb)))
      dbl : ∀ y → E y + E y ≡ E (1ℚ + y)
      dbl y = trans (twice (E y)) (trans (cong (λ z → z * E y) (sym E-one)) (sym (E-add 1ℚ y)))
        where
          twice : ∀ z → z + z ≡ (1ℚ + 1ℚ) * z
          twice = solve-∀
      bound : E (c * L) ≤ E (1ℚ + c * (L - g))
      bound = Q.≤-trans step (Q.≤-reflexive (dbl (c * (L - g))))
      arith : c * L ≤ 1ℚ + c * (L - g) → c * g ≤ 1ℚ
      arith h = Q.≤-trans (Q.≤-reflexive (sym (e₁ c L g)))
                  (Q.≤-trans (Q.+-monoʳ-≤ (c * g - c * L) h) (Q.≤-reflexive (e₂ c L g)))
        where
          e₁ : ∀ c L g → (c * g - c * L) + c * L ≡ c * g
          e₁ = solve-∀
          e₂ : ∀ c L g → (c * g - c * L) + (1ℚ + c * (L - g)) ≡ 1ℚ
          e₂ = solve-∀
      final : c * g ≤ 1ℚ
      final = arith (E-reflects bound)

  -- Quantitative form: g (t+u) = N with t+u > 0, c ≥ 0 gives c N ≤ t+u.
  threshold : ∀ (c L g t+u N : ℚ) {target a b : T} →
    0ℚ < t+u → g * t+u ≡ N →
    E (c * L) ≤ φ target → target ≼ (a ⊕ b) →
    φ a ≤ E (c * (L - g)) → φ b ≤ E (c * (L - g)) →
    c * N ≤ t+u
  threshold c L g t+u N pos gdef lo r ha hb =
    Q.≤-trans (Q.≤-reflexive (trans (cong (c *_) (sym gdef)) (assoc c g t+u)))
      (Q.≤-trans (Q.*-monoʳ-≤-nonNeg t+u {{nonNegative t+u≥0}} (price-gap c L g lo r ha hb))
                 (Q.≤-reflexive (Q.*-identityˡ t+u)))
    where
      t+u≥0 : 0ℚ ≤ t+u
      t+u≥0 = Q.<⇒≤ pos
      assoc : ∀ c g t → c * (g * t) ≡ (c * g) * t
      assoc = solve-∀
