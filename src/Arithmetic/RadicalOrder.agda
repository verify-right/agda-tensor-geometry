{-# OPTIONS --safe --without-K #-}
-- The real order on ℚ[√d] = {a + b√d}, decided by rational comparisons.
--
-- For a rational d > 0 that is not a square (`irr`), the element
-- x = (a , b) ↦ a + b√d is nonnegative iff
--
--   T1 x :  0 ≤ a  and  d b² ≤ a²      (a dominates), or
--   T2 x :  0 ≤ b  and  a² ≤ d b²      (b√d dominates).
--
-- (Sign cases: a, b ≥ 0 gives the larger square; a ≥ 0 > b needs a² ≥ d b²;
-- a < 0 ≤ b needs d b² ≥ a²; a, b < 0 is negative.) The cone NN is closed
-- under + and ×, total (NN x or NN (−x)), and NN x, NN (−x) force x = 0.
-- Hence the relation x ≤ y := NN (y − x) is a total order compatible with
-- + and with multiplication by nonnegatives, and `sqrt-monotone` holds:
-- 0 ≤ x, 0 ≤ y, x² ≤ y² imply x ≤ y.
--
-- This is the instance K = ℚ of Over.Order.Ext; the
-- strict hypothesis 0 < d is the order of ℚ, converted to that of
-- Arithmetic.OrderedDomain.
--
-- Scripts: scripts/c2/check_radical_order.py compares the table with
-- floating-point signs and tests closure and monotonicity.
module Arithmetic.RadicalOrder where

open import Arithmetic.OrderedDomain using (module Lemmas)
import Arithmetic.RadicalOrderOver as Over
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_; _<_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_)

module Order (d : ℚ) (0<d : 0ℚ < d)
  (irr : ∀ a b → a * a ≡ d * (b * b) → a ≡ 0ℚ × b ≡ 0ℚ) where
  open Over.Order.Ext ℚ-domain d (Q.<⇒≤ 0<d , Q.<⇒≢ 0<d) irr public
  private module LE = Lemmas extension

  -- sqrt-monotone: 0 ≤ x, 0 ≤ y, x² ≤ y² imply x ≤ y.
  sqrt-monotone-R : ∀ {x y} → NN x → NN y → NN (y ⊗ y ⊕ ⊖ (x ⊗ x)) → NN (y ⊕ ⊖ x)
  sqrt-monotone-R {x} {y} nx ny h = LE.sqrt-monotone {x} {y} (NN⇒≥0 {x} nx) (NN⇒≥0 {y} ny) h
