{-# OPTIONS --safe --without-K #-}
-- The root law for a continuation-valued rational cost.
--
-- Fix a commutative monoid, a cost relation C (Algebra.CostSaturation) and an
-- answer type A.  J is the continuation monad of Algebra.CostContinuation,
-- J X = (X → A) → A: Moggi, Notions of computation and monads, Information
-- and Computation 93 (1991), 55–92,
-- https://doi.org/10.1016/0890-5401(91)90052-4.
--
--   H x r = ∀ δ > 0. J (C x (r + δ)).
--
-- rep k x is the product of suc k copies of x, and natQ (suc k) is the
-- rational suc k, both taken from Algebra.CostSaturation (natQ (suc n) =
-- 1ℚ + natQ n and natQ zero = 0ℚ).  The relation assumes upward closure and
-- the root law
--   C (rep k x) (natQ (suc k) * r) → C x r.
-- The same law holds for H.  Bind the hypothesis at the slack
-- natQ (suc k) * δ.  That slack is positive: natQ (suc k) is 1ℚ plus a
-- nonnegative, and δ is positive.  Return the root of the witnessed cost
-- after raising it along
--   natQ (suc k) * r + natQ (suc k) * δ ≡ natQ (suc k) * (r + δ).
-- This is Algebra.CostSaturation.H-root with the continuation monad in place
-- of double negation.  The root law is the one used for prices in Strassen,
-- The asymptotic spectrum of tensors, J. reine angew. Math. 384 (1988),
-- 102–152, https://eudml.org/doc/153001.  No excluded middle or function
-- extensionality is used.
open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.CostSaturation as Saturation
open Saturation using (CostRelation)

module Algebra.CostContinuationRoot {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; _+_; _*_; 1ℚ; NonNegative; Positive)
open import Data.Rational.Properties
  using (≤-reflexive; pos+nonNeg⇒pos; nonNeg+nonNeg⇒nonNeg; pos*pos⇒pos)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open CommutativeMonoid M using (Carrier)
open CostRelation R using (C; up; root)
open import Algebra.CostContinuation A

-- Power and the rational image of a natural number, at this monoid.
rep : ℕ → Carrier → Carrier
rep = Saturation.rep M

natQ : ℕ → ℚ
natQ = Saturation.natQ M

-- Continuation saturation of C at threshold r.
H : Carrier → ℚ → Set (p ⊔ˡ ℓa)
H x r = ∀ δ .{{_ : Positive δ}} → J (C x (r + δ))

private
  -- natQ n is n as a rational, hence nonnegative, and natQ (suc k) is positive.
  natQ-nn : ∀ n → NonNegative (natQ n)
  natQ-nn zero = _
  natQ-nn (suc n) = nonNeg+nonNeg⇒nonNeg 1ℚ {{_}} (natQ n) {{natQ-nn n}}

  natQ-pos : ∀ k → Positive (natQ (suc k))
  natQ-pos k = pos+nonNeg⇒pos 1ℚ (natQ k) {{natQ-nn k}}

  -- Left distributivity, reassembling the scaled threshold.
  scale : ∀ n r δ → n * r + n * δ ≡ n * (r + δ)
  scale = solve-∀

-- A continuation cost of the (suc k)-fold power at natQ (suc k) * r
-- is a continuation cost of x at r.
H-root : ∀ {x r} k → H (rep k x) (natQ (suc k) * r) → H x r
H-root {r = r} k h δ =
  bind (h (natQ (suc k) * δ)
          {{pos*pos⇒pos (natQ (suc k)) {{natQ-pos k}} δ}})
       (λ c → return (root k (up c (≤-reflexive (scale (natQ (suc k)) r δ)))))
