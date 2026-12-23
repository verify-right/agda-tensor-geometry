{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.PlanarEdgeSeparation: a point outside the hull of a
-- non-collinear list is strictly right of an edge supporting the list.
module Arithmetic.PlanarEdgeSeparationExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear; EdgeWitness; edge-separation)
open import Arithmetic.PlanarHull using (InHull)
open import Data.List.Base using (List)
open import Relation.Nullary.Negation.Core using (¬_)

outside-is-right-of-an-edge : ∀ {Z : List Point} {x} → NonCollinear Z → ¬ InHull Z x → EdgeWitness Z x
outside-is-right-of-an-edge = edge-separation
