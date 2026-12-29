{-# OPTIONS --safe --without-K #-}
-- A pin is unchanged when the cancelled carrier is replaced by a
-- monoid-equal carrier.
--
-- Fix a commutative monoid M, a cost relation C (Algebra.CostSaturation)
-- and an answer type A.  Pinned and LowerBound are those of
-- Algebra.CostContinuationPin.  H-cong is congruence of the continuation
-- cost in Algebra.CostContinuationUnit.  That cost is the continuation
-- saturation of Algebra.CostContinuationUp, on the continuation monad of
-- Algebra.CostContinuation.
--
-- If a ≈ b and a is pinned, then b is pinned.  H-cong along a ≈ b sends a
-- lower bound of b to a lower bound of a.  H-cong along ∙-cong refl
-- (sym (a ≈ b)) sends H (x ∙ b) r to H (x ∙ a) r.  The pin of a returns
-- H x t.  A class without a pin hypothesis stays unpinned.
--
-- No excluded middle or function extensionality is used.  The pin of the
-- monoid unit is not reproved.  This is not a dichotomy, a bisection, a
-- pin step, or a readout.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)

module Algebra.CostContinuationPinCong {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open CommutativeMonoid M using (Carrier; _∙_; _≈_; ∙-cong; refl; sym)
open import Algebra.CostContinuationPin M R A using (Pinned; LowerBound)
open import Algebra.CostContinuationUnit M R A using (H-cong)

-- Monoid equality transports a pin.
pinned-cong : ∀ {a b} → a ≈ b → Pinned a → Pinned b
pinned-cong {a} {b} a≈b pin s lb {x} {r} {t} r≤t+s hxb =
  pin s lb-a {x} {r} {t} r≤t+s
    (H-cong {x ∙ b} {x ∙ a} {r} (∙-cong (refl {x}) (sym a≈b)) hxb)
  where
    lb-a : LowerBound a s
    lb-a u ha = lb u (H-cong {a} {b} {u} a≈b ha)
