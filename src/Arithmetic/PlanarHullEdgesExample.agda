{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.PlanarHullEdges: a quadrilateral's hull is cut out
-- by the supporting edges of its four vertices.
module Arithmetic.PlanarHullEdgesExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarHullEdges using (InEdgeHalfPlanes; hull⇔edges)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_×_)

quadrilateral : ∀ (a b c d x : Point) → NonCollinear (a ∷ b ∷ c ∷ d ∷ []) →
  (InHull (a ∷ b ∷ c ∷ d ∷ []) x → InEdgeHalfPlanes (a ∷ b ∷ c ∷ d ∷ []) x)
  × (InEdgeHalfPlanes (a ∷ b ∷ c ∷ d ∷ []) x → InHull (a ∷ b ∷ c ∷ d ∷ []) x)
quadrilateral a b c d x nc = hull⇔edges nc
