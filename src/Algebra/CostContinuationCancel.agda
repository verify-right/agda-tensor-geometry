{-# OPTIONS --safe --without-K #-}
-- Cancellation for a cost relation lifts to its continuation cost.
--
-- Fix a commutative monoid, a cost relation C (Algebra.CostSaturation) and an
-- answer type A.  J is the continuation monad of Algebra.CostContinuation,
-- J X = (X → A) → A: Moggi, Notions of computation and monads, Information
-- and Computation 93 (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4.
-- H is the continuation predicate of Algebra.CostContinuationUp,
--
--   H x r = ∀ δ > 0. J (C x (r + δ)).
--
-- A carrier z is pinned (Algebra.CostContinuationPin) when every rational s
-- that bounds z from below in H cancels: r ≤ t + s and H (x ∙ z) r give H x t.
--
-- Assume cancellation for C.  If s bounds z from below in C, then r ≤ t + s
-- and C (x ∙ z) r give C x t.  The same s then cancels in H.
--
-- At a positive slack δ, H (x ∙ z) r supplies J (C (x ∙ z) (r + δ)).  The
-- hypothesis asks for a lower bound in C.  C⇒H sends C z u to H z u, so the
-- given bound in H yields s ≤ u.  Monotonicity of addition sends r ≤ t + s to
-- r + δ ≤ (t + s) + δ.  The ring identity (t + s) + δ ≡ (t + δ) + s, the same
-- rearrangement as Algebra.CostSatLift.pinned-lift, sends that inequality to
-- r + δ ≤ (t + δ) + s.  The hypothesis returns C x (t + δ).  return passes
-- that witness to the continuation demanded by H x t.
--
-- This is Algebra.CostSatLift.pinned-lift with J in place of double negation.
-- No excluded middle, double-negation elimination, or function extensionality
-- is used.  The pin of the monoid unit is not reproved.  This is not a
-- dichotomy, a bisection, or a pin of a fresh class.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)

module Algebra.CostContinuationCancel {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open import Algebra.CostContinuation A using (bind; return)
open import Algebra.CostContinuationPin M R A using (Pinned)
open import Algebra.CostContinuationUp M R A using (H; C⇒H)
open import Data.Rational.Base using (_+_; _≤_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_)

open CommutativeMonoid M using (_∙_)
open CostRelation R using (C)

-- Cancellation of z for C gives cancellation for H.
cancel-lift : ∀ {z} →
  (∀ s → (∀ u → C z u → s ≤ u) →
         ∀ {x r t} → r ≤ t + s → C (x ∙ z) r → C x t) →
  Pinned z
cancel-lift {z} pin s lbH {x} {r} {t} le hxz = goal
  where
    -- (t + s) + δ ≡ (t + δ) + s, as in Algebra.CostSatLift.pinned-lift.
    re : ∀ t s δ → (t + s) + δ ≡ (t + δ) + s
    re = solve-∀

    goal : H x t
    goal δ =
      bind (hxz δ) (λ (c : C (x ∙ z) (r + δ)) →
        return (pin s (λ u cu → lbH u (C⇒H cu)) {x} {r + δ} {t + δ}
                    (≤-trans (+-mono-≤ le (≤-refl {δ})) (≤-reflexive (re t s δ)))
                    c))
