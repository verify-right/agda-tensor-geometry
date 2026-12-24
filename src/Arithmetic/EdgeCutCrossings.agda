{-# OPTIONS --safe --without-K #-}
-- The crossings of a line with the hull of a list of points, without a chord hypothesis.
--
-- Setting. Z is a list of points with a ∈ Z strictly left and b ∈ Z strictly right of the
-- line of (p, q), and the line meets conv Z in two distinct points: p ≠ q lie in conv Z.
--
-- Theorem `crossings-of-polygon`: Crossings p q Z.
-- Proof. Forget the order of the crossings of Arithmetic.EdgeCutCrossingsOrdered.
module Arithmetic.EdgeCutCrossings where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EdgeCutCrossingsOrdered using (crossings-ordered)
open import Arithmetic.EdgeCutGeometry using (Crossings)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Data.Empty using (⊥)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Rational.Base using (0ℚ; _<_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module _ (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
  (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

  crossings-of-polygon : Crossings p q Z
  crossings-of-polygon = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
