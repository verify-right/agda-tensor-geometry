{-# OPTIONS --safe --without-K #-}
-- The chord of a cut of the sorted rotation of a polygon.
--
-- Theorem `rotated-chord-side`. Let T = t-ordered-rotation P u
-- (Arithmetic.ClipRotateSorted) and let X cut the walk D ++ U of T. Then
-- ⟨(u₂,−u₁), Σ run⟩ ≥ 0 (Arithmetic.ClipChordSide.chord-side), and by
-- Arithmetic.ClipChordPosition.chord-position the chord follows every falling
-- and precedes every rising edge in the weak angular order.
module Arithmetic.ClipChordRotated where

open import Arithmetic.ClipChordPosition using (along; cut-chord-position)
open import Arithmetic.ClipChordSide using (chord-side)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation)
open import Arithmetic.ClipZeroOrder using (ZeroOrder)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Polygon; Vec; dot; cross)
open import Data.Product.Base using (_×_)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_)

module _ {P : Polygon} {u : Vec} (T : TOrderedRotation P u) where
  private
    S = TOrderedRotation.sorted T
    R = SortedRotation.base S

  -- Theorem. The chord points along (u₂, −u₁).
  rotated-chord-side : ∀ {c p₀} (X : Cut u c p₀ (Rotation.D R) (Rotation.U R)) →
    0ℚ ≤ along u (sumV (run X))
  rotated-chord-side X = chord-side (Rotation.falling R) (Rotation.rising R)
    (SortedRotation.D-sorted S) (SortedRotation.U-sorted S) (ZeroOrder.U-zero (TOrderedRotation.zeros T)) X

  -- Theorem. The chord follows the falling and precedes the rising edges.
  rotated-chord-position : ∀ {c p₀} (X : Cut u c p₀ (Rotation.D R) (Rotation.U R)) →
    (∀ x → dot u x ≤ 0ℚ → 0ℚ ≤ cross x (sumV (run X))) × (∀ y → 0ℚ ≤ dot u y → 0ℚ ≤ cross (sumV (run X)) y)
  rotated-chord-position X = cut-chord-position X (rotated-chord-side X)
