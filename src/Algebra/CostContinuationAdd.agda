{-# OPTIONS --safe --without-K #-}
-- Addition of a continuation-valued rational cost.
--
-- Fix a commutative monoid, a cost relation C (Algebra.CostSaturation) and an
-- answer type A.  J is the continuation monad of Algebra.CostContinuation,
-- J X = (X → A) → A: Moggi, Notions of computation and monads, Information
-- and Computation 93 (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4.
-- Only the addition and upward laws of C are used.
--
--   H x r = ∀ δ > 0. J (C x (r + δ)).
--
-- H x r and H y s give H (x ∙ y) (r + s).  Bind both premises at slack δ/2,
-- add the witnessed costs, and lift along the ring identity
--   (r + δ/2) + (s + δ/2) ≡ (r + s) + δ.
-- Positivity of δ/2 is the product of the positive rationals ½ and δ.
-- No excluded middle or function extensionality is used.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)

module Algebra.CostContinuationAdd {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open import Data.Rational.Base using (ℚ; _+_; _*_; ½; Positive)
open import Data.Rational.Properties using (≤-reflexive; pos*pos⇒pos)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open CommutativeMonoid M using (Carrier; _∙_)
open CostRelation R using (C; up; add)
open import Algebra.CostContinuation A

private
  half : ∀ δ .{{_ : Positive δ}} → Positive (½ * δ)
  half δ = pos*pos⇒pos ½ δ

  -- The two half-slacks sum to the full slack.
  join : ∀ r s δ → (r + ½ * δ) + (s + ½ * δ) ≡ (r + s) + δ
  join = solve-∀

-- Continuation saturation of C at threshold r.
H : Carrier → ℚ → Set (p ⊔ˡ ℓa)
H x r = ∀ δ .{{_ : Positive δ}} → J (C x (r + δ))

-- Addition: bind both premises at slack δ/2 and lift the sum of the witnessed costs.
H-add : ∀ {x y r s} → H x r → H y s → H (x ∙ y) (r + s)
H-add {r = r} {s = s} hx hy δ =
  bind (hx (½ * δ) {{half δ}})
       (λ a → bind (hy (½ * δ) {{half δ}})
                   (λ b → return (up (add a b) (≤-reflexive (join r s δ)))))
