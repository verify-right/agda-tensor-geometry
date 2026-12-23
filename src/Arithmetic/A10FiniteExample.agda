{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.A10Finite: the triangle of FarPointNestedExample in
-- the hexagon with ρ = 3, t = 7. A radical tower with the lengths of `needed`
-- gives PerMonoFor for (triangle, hexagon); no PerMono for all polygons is used.
-- Neither the tower nor the list `needed` is evaluated.
module Arithmetic.A10FiniteExample where

open import Arithmetic.A10Finite using (needed; permono-for; PerMonoFor)
open import Arithmetic.ClipStep using (Hull)
open import Arithmetic.FarPointHexagon using (hexagon; SW; far-in-hull)
open import Arithmetic.FarPointNestedExample using (triangle; Z; nc; inbox; cx; cy; ρ; t; 0<ρ; ρ<t)
open import Arithmetic.FiniteLengthTower using (FiniteTower; finite-tower)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Polygon; Vec; vertices; edges)
open import Arithmetic.RadicalTowerOrder using (Level)
open import Arithmetic.ConvexSplit using (Point)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Product.Base using (∃; _,_)
open import Data.Rational.Base using (0ℚ)

incl : ∀ {z} → z ∈ Z → Hull (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) z
incl m = far-in-hull cx cy ρ t 0<ρ ρ<t Z inbox (∈-++⁺ˡ m)

-- Two polygons, the first non-collinear and with its vertices in the hull of
-- the second. Statements about a value of this type leave the list `needed`
-- unevaluated.
record Nested : Set where
  field
    P : Polygon
    p : Vec
    Q : Polygon
    q : Vec
    noncollinear : NonCollinear (vertices p (edges P))
    inside : ∀ {z} → z ∈ vertices p (edges P) → Hull Q q z

module _ (I : Nested) where
  open Nested I

  lengths-needed : List Point
  lengths-needed = needed P p Q q noncollinear inside

  -- In the tower T the perimeter of P is at most that of Q.
  MonotoneIn : FiniteTower lengths-needed → Set
  MonotoneIn T = PerMonoFor (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) P p Q q

  monotone-in : ∀ T → MonotoneIn T
  monotone-in T = permono-for P p Q q noncollinear inside
    (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) (FiniteTower.lengths T)

  monotone : ∃ MonotoneIn
  monotone = finite-tower lengths-needed , λ {pP} {pQ} → monotone-in (finite-tower lengths-needed) {pP} {pQ}

triangle-in-hexagon : Nested
triangle-in-hexagon = record
  { P = triangle ; p = 0ℚ , 0ℚ
  ; Q = hexagon ρ t 0<ρ ρ<t ; q = SW cx cy ρ t 0<ρ ρ<t
  ; noncollinear = nc ; inside = incl
  }

-- Some radical tower has the needed lengths, and in it the perimeter of the
-- triangle is at most that of the hexagon.
triangle≤hexagon : ∃ (MonotoneIn triangle-in-hexagon)
triangle≤hexagon = monotone triangle-in-hexagon
