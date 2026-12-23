{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.HullHalfPlane: a left half-plane of an edge that
-- contains two points contains the segment between them.
module Arithmetic.HullHalfPlaneExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.HullHalfPlane using (hull-left)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Data.List.Base using (_∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Rational.Base using (0ℚ; _≤_)
open import Relation.Binary.PropositionalEquality using (refl)

two-points : ∀ (p q a b x : Point) → (∀ {z} → z ∈ (a ∷ b ∷ []) → 0ℚ ≤ orient p q z) →
  InHull (a ∷ b ∷ []) x → 0ℚ ≤ orient p q x
two-points p q a b x h = hull-left p q h
