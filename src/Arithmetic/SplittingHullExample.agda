{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.SplittingHull and Arithmetic.SplittingNode (types only).
module Arithmetic.SplittingHullExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (meet)
open import Arithmetic.CutTreeMeasure using (Y⁺)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.SplittingChooser
open import Arithmetic.SplittingHull
open import Arithmetic.SplittingNode
open import Arithmetic.SplittingSeam
open import Data.Fin.Subset using (Subset; _∈_; _⊆_)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base using (0ℚ; _≤_)
open import Data.Vec.Base using (Vec)
open import Data.Nat.Base using (ℕ)

-- The seam extremes lie in the seam K of any cut with added sites C.
extremes-in-K : ∀ {n} (pts : Vec Point n) {Z} (w : SplitWitness pts Z) (C : Subset n) →
  seamMask pts w ⊆ meet (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z C
extremes-in-K = seam⊆K

-- Sites on the closed positive side lie in the hull of Y⁺.
closed-side-in-hull : ∀ {n} (pts : Vec Point n) {Z} (w : SplitWitness pts Z) {z} → z ∈ Z →
  0ℚ ≤ orient (P pts (proj₁ w)) (P pts (proj₁ (proj₂ w))) (P pts z) →
  InHull (Pts pts (Y⁺ (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z (seamMask pts w))) (P pts z)
closed-side-in-hull pts = hull⁺-site pts
