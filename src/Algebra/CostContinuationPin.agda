{-# OPTIONS --safe --without-K #-}
-- The monoid unit cancels in a continuation cost.
--
-- Fix a commutative monoid M, a cost relation C (Algebra.CostSaturation) and
-- an answer type A.  H is the continuation saturation defined in
-- Algebra.CostContinuationUp and Algebra.CostContinuationUnit,
--
--   H x r = ∀ δ > 0. J (C x (r + δ)),
--
-- where J X = (X → A) → A is the continuation monad of Moggi, Notions of
-- computation and monads, Information and Computation 93 (1991), 55–92,
-- https://doi.org/10.1016/0890-5401(91)90052-4.  H-unit is availability of
-- the monoid unit at cost 0ℚ.
--
-- A rational s is a lower bound for a carrier a when H a u implies s ≤ u.
-- The carrier a is pinned when every such s cancels: r ≤ t + s and
-- H (x ∙ a) r give H x t.
--
-- The monoid unit is pinned.  The lower bound at H ε 0ℚ forces s ≤ 0ℚ, so
-- t + s ≤ t + 0ℚ.  The ring identity t ≡ t + 0ℚ then gives t + s ≤ t, and
-- therefore r ≤ t.  Right identity of the monoid sends H (x ∙ ε) r to H x r,
-- and upward closure raises the threshold from r to t.  This is the argument
-- of Algebra.CostSaturation.unit-pinned.  No excluded middle, double-negation
-- elimination, or function extensionality is used.  The result is only the
-- monoid unit, not a pin for an arbitrary class, a dichotomy, a bisection,
-- or a lower bound.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)

module Algebra.CostContinuationPin {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open import Data.Rational.Base using (ℚ; _+_; 0ℚ; _≤_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (sym to ≡-sym)

open CommutativeMonoid M using (Carrier; _∙_; ε; identityʳ)
open import Algebra.CostContinuationUp M R A using (H; H-up)
open import Algebra.CostContinuationUnit M R A using (H-cong; H-unit)

private
  -- r ≡ r + 0ℚ, the shift used by Algebra.CostSaturation.unit-pinned.
  shift : ∀ r → r ≡ r + 0ℚ
  shift = solve-∀

-- s bounds every continuation cost of a from below.
LowerBound : Carrier → ℚ → Set _
LowerBound a s = ∀ u → H a u → s ≤ u

-- A lower bound s of a cancels in the continuation cost of x ∙ a.
Pinned : Carrier → Set _
Pinned a = ∀ s → LowerBound a s → ∀ {x r t} → r ≤ t + s → H (x ∙ a) r → H x t

-- The monoid unit is pinned.
unit-pinned : Pinned ε
unit-pinned s lb {x} {r} {t} r≤t+s hx =
  H-up {x} {r} {t}
    (H-cong {x ∙ ε} {x} {r} (identityʳ x) hx)
    (≤-trans {r} {t + s} {t} r≤t+s (t+s≤t {t}))
  where
    s≤0 : s ≤ 0ℚ
    s≤0 = lb 0ℚ H-unit
    t+s≤t : ∀ {t} → t + s ≤ t
    t+s≤t {t} = ≤-trans (+-mono-≤ (≤-refl {t}) s≤0) (≤-reflexive (≡-sym (shift t)))
