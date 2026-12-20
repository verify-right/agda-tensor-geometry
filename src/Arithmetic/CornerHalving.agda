{-# OPTIONS --safe --without-K #-}
-- Clearing the halving step in Eto's proof of joint convexity.
--
-- T. Eto, "The Integers We Thought We Knew" (arXiv:2612.04265v1), proof of
-- Theorem A.11(a), §A.2.2 ("Several moving legs"), displays
--
--   p_mid ≤ (1/2 − t)(p00 + p11) + t(p01 + p10)                         (Uk(t))
--
-- and reduces Uk(t) to Uk(t/2) via the midpoint c = ((p00−p10)+(p01−p11))/2
-- and the correction Γ = p01 + p10 − p00 − p11. The step from Uk(t) to the
-- halved bound uses the algebraic identity
--
--   (1/2 − t)(p00 + p11) + t(p01 + p10) − tΓ/2 = (p00 + p11)/2 + tΓ/2.
--
-- This is a pure ring identity in ℚ: it holds for every t, p00, p01, p10,
-- p11, with no sign hypothesis on Γ. (Checking: write s = p00+p11,
-- d = p01+p10, so Γ = d−s. Both sides equal s/2 + tΓ/2 exactly, since
-- (1/2−t)s + td − tΓ/2 = s/2 − ts + td − t(d−s)/2 = s/2 + t(d−s)/2 = s/2 + tΓ/2.)
--
-- Eto never needs this as an inequality with an error term: it is an exact
-- substitution, used only to rewrite the right-hand side of Uk(t) into the
-- form (p00+p11)/2 + tΓ/2 before combining it with the one-moving-leg bound.
-- The "common error" in the task description refers to the O(1/n) slack
-- a_ij, b_ij ≤ p_ij that appears earlier in the same argument (§A.2.2,
-- "aij, bij ≤ pij"), not to this identity, which is exact.
module Arithmetic.CornerHalving where

open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; ½)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_)

-- The correction term Γ = p01 + p10 − p00 − p11.
Γ : ℚ → ℚ → ℚ → ℚ → ℚ
Γ p00 p01 p10 p11 = (p01 + p10) - (p00 + p11)

-- The clearing-denominators identity behind Eto's halving step Uk(t) ⇒
-- Uk(t/2): no hypothesis on t, p00, p01, p10, p11, or on the sign of Γ.
corner-halving : ∀ p00 p01 p10 p11 t →
  (½ - t) * (p00 + p11) + t * (p01 + p10) - t * ((p01 + p10) - (p00 + p11)) * ½
  ≡ ½ * (p00 + p11) + t * ((p01 + p10) - (p00 + p11)) * ½
corner-halving = solve-∀

-- Restated with the named correction term Γ, matching Eto's notation.
corner-halving-Γ : ∀ p00 p01 p10 p11 t →
  (½ - t) * (p00 + p11) + t * (p01 + p10) - t * Γ p00 p01 p10 p11 * ½
  ≡ ½ * (p00 + p11) + t * Γ p00 p01 p10 p11 * ½
corner-halving-Γ p00 p01 p10 p11 t = corner-halving p00 p01 p10 p11 t
