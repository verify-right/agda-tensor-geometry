{-# OPTIONS --safe --without-K #-}
-- Continuation dichotomies for an upward-closed cost.
--
-- Fix the answer type CostContinuationLower.A.  J X = (X → A) → A is the
-- continuation monad of Algebra.CostContinuation (Moggi, Notions of
-- computation and monads, Information and Computation 93 (1991), 55–92,
-- https://doi.org/10.1016/0890-5401(91)90052-4).
--
-- For an upward-closed F, the fixed-price split at s is
--   λ k → k (inj₂ (λ u lt h → k (inj₁ (up h (<⇒≤ lt))))).
-- The continuation is offered every strict cost as a reason to answer, and
-- any such cost is raised to s and offered again as an exact price.  No
-- case split on the availability of F a s is required.
--
-- The full dichotomy, for a cost stable under J in the sense of
-- CostAnswerBound.join, is
--   λ k → k (inj₁ (λ r → join (λ reject → k (inj₂ (r , λ u lt h → reject (up h (<⇒≤ lt))))))).
-- One call returns either a cost at every rational threshold, or one
-- threshold s such that every strict cost below s answers.  The choice is
-- not a countable family of excluded-middle instances.
--
-- Both are instantiated at CostContinuationRel.continuation.  They are not
-- the order-valued lower bound of CostContinuationPin.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Data.Rational.Base using (ℚ)

module Algebra.CostAnswerSplit {c ℓ p}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (D : CommutativeMonoid.Carrier M)
  (L : ℚ)
  where

open import Algebra.CostAnswerBound M R D L using (A; F; join; B)
open import Algebra.CostContinuation A using (J)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base using (_≤_; _<_)
open import Data.Rational.Properties using (<⇒≤)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open CommutativeMonoid M using (Carrier)
open import Algebra.CostContinuationRel M R A using (continuation)
open CostRelation continuation using () renaming (up to F-up)

-- Exact price at s, or every strict cost below s answers.
fixed-split : ∀ {a s} → J (F a s ⊎ (∀ u → u < s → F a u → A))
fixed-split {a} {s} k =
  k (inj₂ (λ u lt h → k (inj₁ (F-up h (<⇒≤ lt)))))

-- A cost at every threshold, or one relative bound B F a s.
full-split : ∀ a → J ((∀ r → F a r) ⊎ Σ ℚ (λ s → B a s))
full-split a k =
  k (inj₁ (λ r → join {x = a} {r = r} (λ reject →
    k (inj₂ (r , (λ u lt h → reject (F-up {a} {u} {r} h (<⇒≤ lt))))))))
