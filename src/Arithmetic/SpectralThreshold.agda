{-# OPTIONS --safe --without-K #-}
-- Conditional n/ρ threshold for the crossing bound, over ℚ.
--
-- CONDITIONAL: every result assumes the abstract `Price` and `Exp` records of
-- `Arithmetic.PriceGap`. No model is constructed; no spectral plane
-- (`HasNonTreeWireMetric`) and no Theorem 1.2 is claimed.
--
-- Data: t+u > 0, a, ρ with d = a − ρ, saving g with g·(t+u) = d·d.
-- (Euclidean origin of g: ε = d/(t+u), cost 2(t+u) − 2εd + ε²(t+u); the
-- bound max(‖tu+u′v‖,‖tu−u′v‖)² ≥ t²+u′² is `CrossingGeometry.crossing-max`.
-- Constants audited in reports/SP-3-audit-notes.md.)
--
-- Signatures:
--   saving-identity : ε*(t+u) ≡ d → g*(t+u) ≡ d*d → -(2εd) + ε²(t+u) ≡ - g
--   threshold-form  : (price-gap premises with n as c) → n*(d*d) ≤ t+u
--   no-large-n      : same premises, t+u < n*(d*d) → ⊥
--   n-over-ρ        : q*(d*d) ≡ t+u → 0 < d*d → q < n → premises → ⊥
--                     (q = (t+u)/(a−ρ)², so n > (t+u)/(a−ρ)² is contradictory)
-- Edge cases t+u = 0, a ≤ ρ appear as the hypotheses 0 < t+u, 0 < d*d.
module Arithmetic.SpectralThreshold where

open import Data.Empty using (⊥)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; positive; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)

open import Arithmetic.PriceGap

-- The ε-optimisation. With ε(t+u) = d the saving 2εd − ε²(t+u) equals εd,
-- and g = εd satisfies g(t+u) = d·d.
saving-identity : ∀ (ε d t+u : ℚ) → ε * t+u ≡ d →
  (1ℚ + 1ℚ) * ε * d - ε * ε * t+u ≡ ε * d
saving-identity ε d t+u h =
  trans (cong (λ z → (1ℚ + 1ℚ) * ε * d - z) (trans (assoc ε t+u) (cong (ε *_) h))) ring
  where
    assoc : ∀ ε t → ε * ε * t ≡ ε * (ε * t)
    assoc = solve-∀
    ring : (1ℚ + 1ℚ) * ε * d - ε * d ≡ ε * d
    ring = ring2 ε d
      where ring2 : ∀ x y → (1ℚ + 1ℚ) * x * y - x * y ≡ x * y
            ring2 = solve-∀

gap-of-saving : ∀ (ε d t+u : ℚ) → ε * t+u ≡ d → (ε * d) * t+u ≡ d * d
gap-of-saving ε d t+u h = trans (rearr ε d t+u) (cong (d *_) h)
  where
    rearr : ∀ ε d t → (ε * d) * t ≡ d * (ε * t)
    rearr = solve-∀

module _ (P : Price) (X : Exp) where
  open Price P

  threshold-form : ∀ (n L g t+u d : ℚ) {target a b : T} →
    0ℚ < t+u → g * t+u ≡ d * d →
    Exp.E X (n * L) ≤ φ target → target ≼ (a ⊕ b) →
    φ a ≤ Exp.E X (n * (L - g)) → φ b ≤ Exp.E X (n * (L - g)) →
    n * (d * d) ≤ t+u
  threshold-form n L g t+u d = threshold P X n L g t+u (d * d)

  no-large-n : ∀ (n L g t+u d : ℚ) {target a b : T} →
    0ℚ < t+u → g * t+u ≡ d * d →
    Exp.E X (n * L) ≤ φ target → target ≼ (a ⊕ b) →
    φ a ≤ Exp.E X (n * (L - g)) → φ b ≤ Exp.E X (n * (L - g)) →
    t+u < n * (d * d) → ⊥
  no-large-n n L g t+u d pos gd lo r ha hb big =
    Q.≤⇒≯ (threshold-form n L g t+u d pos gd lo r ha hb) big

  -- n > q = (t+u)/(a−ρ)², with d = a − ρ and d·d > 0.
  n-over-ρ : ∀ (n q L g t+u d : ℚ) {target a b : T} →
    0ℚ < t+u → g * t+u ≡ d * d → q * (d * d) ≡ t+u → 0ℚ < d * d → q < n →
    Exp.E X (n * L) ≤ φ target → target ≼ (a ⊕ b) →
    φ a ≤ Exp.E X (n * (L - g)) → φ b ≤ Exp.E X (n * (L - g)) → ⊥
  n-over-ρ n q L g t+u d pos gd qd dpos qn lo r ha hb =
    no-large-n n L g t+u d pos gd lo r ha hb
      (Q.<-≤-trans (Q.≤-<-trans (Q.≤-reflexive (sym qd))
        (Q.*-monoˡ-<-pos (d * d) {{positive dpos}} qn)) Q.≤-refl)
