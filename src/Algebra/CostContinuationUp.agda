{-# OPTIONS --safe --without-K #-}
-- Upward closure of a continuation-valued rational cost.
--
-- Fix a commutative monoid, a cost relation C (Algebra.CostSaturation) and an
-- answer type A.  J is the continuation monad of Algebra.CostContinuation,
-- J X = (X → A) → A: Moggi, Notions of computation and monads, Information
-- and Computation 93 (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4.
-- Only the upward law of C is used.
--
--   H x r = ∀ δ > 0. J (C x (r + δ)).
--
-- C x r implies H x r, because r ≤ r + δ.  H is upward closed in the threshold:
-- H x r and r ≤ s give H x s.  If H x (r + ε) holds for every ε > 0, then H x r.
-- The proof feeds the slack δ/2 twice, binds, and lifts the witnessed cost along
-- (r + δ/2) + δ/2 ≡ r + δ.  For a positive width w,
--   u ≤ s + w  implies  (½ * s + ½ * u) + ½ * (½ * w) ≤ s + (½ * w + ½ * (½ * w)),
-- by left multiplication by the nonnegative rational ½ and the ring identity
-- that collects those halves.  No excluded middle or function extensionality
-- is used.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)

module Algebra.CostContinuationUp {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open import Data.Rational.Base using (ℚ; _+_; _*_; ½; Positive; _≤_)
open import Data.Rational.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-identityʳ
        ; *-monoˡ-≤-nonNeg; nonNegative⁻¹; pos⇒nonNeg; pos*pos⇒pos)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (sym to ≡-sym)

open CommutativeMonoid M using (Carrier)
open CostRelation R using (C; up)
open import Algebra.CostContinuation A

private
  half : ∀ δ .{{_ : Positive δ}} → Positive (½ * δ)
  half δ = pos*pos⇒pos ½ δ

  -- r ≤ r + δ for δ > 0, from r ≡ r + 0 and 0 ≤ δ.
  slack-≤ : ∀ r δ .{{_ : Positive δ}} → r ≤ r + δ
  slack-≤ r δ =
    ≤-trans (≤-reflexive (≡-sym (+-identityʳ r)))
            (+-mono-≤ (≤-refl {r}) (nonNegative⁻¹ δ {{pos⇒nonNeg δ}}))

  -- The two halves of a positive slack sum to the slack.
  split : ∀ r δ → (r + ½ * δ) + ½ * δ ≡ r + δ
  split = solve-∀

  -- Collect ½ * s + ½ * (s + w) and a quarter of w into s and three quarters of w.
  widened : ∀ s w →
            (½ * s + ½ * (s + w)) + ½ * (½ * w) ≡ s + (½ * w + ½ * (½ * w))
  widened = solve-∀

-- Continuation saturation of C at threshold r.
H : Carrier → ℚ → Set (p ⊔ˡ ℓa)
H x r = ∀ δ .{{_ : Positive δ}} → J (C x (r + δ))

-- An available cost is a continuation cost: raise the threshold by any δ > 0.
C⇒H : ∀ {x r} → C x r → H x r
C⇒H cx δ = return (up cx (slack-≤ _ δ))

-- Upward closure in the threshold.
H-up : ∀ {x r s} → H x r → r ≤ s → H x s
H-up hx r≤s δ =
  bind (hx δ) (λ c → return (up c (+-mono-≤ r≤s (≤-refl {δ}))))

-- Stability under vanishing slack.
H-stable : ∀ {x r} → (∀ ε .{{_ : Positive ε}} → H x (r + ε)) → H x r
H-stable {r = r} h δ =
  bind (h (½ * δ) {{half δ}} (½ * δ) {{half δ}})
       (λ c → return (up c (≤-reflexive (split r δ))))

-- Half of an upper cost, widened by a quarter of a positive width, stays below
-- the same lower endpoint plus the shrunk width ½*w + ½*(½*w).
half-slack : ∀ {s u w} .{{_ : Positive w}} → u ≤ s + w →
             (½ * s + ½ * u) + ½ * (½ * w) ≤ s + (½ * w + ½ * (½ * w))
half-slack {s} {w = w} u≤ =
  ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {½ * s}) (*-monoˡ-≤-nonNeg ½ u≤))
                    (≤-refl {½ * (½ * w)}))
          (≤-reflexive (widened s w))
