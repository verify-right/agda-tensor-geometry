{-# OPTIONS --safe --without-K #-}
-- One polygon for a finite point set, with its rotation and width in every direction.
--
-- For a nonempty list L of rational points, `hullPolygon` (Arithmetic.HullPolygon,
-- Andrew's monotone chain) gives one angle-sorted polygon P and a start point p
-- with conv L = conv (vertices p (edges P)). The polygon does not depend on a
-- direction u. For every u this module collects, from existing theorems:
--
--   * `sorted-rotation` (Arithmetic.ClipRotateSorted): the edge list is cut at
--     a point depending on u and rotated into D ++ U, with ⟨u,·⟩ ≤ 0 and
--     angle-sorted on D, ⟨u,·⟩ ≥ 0 and angle-sorted on U (falling, then rising);
--   * `projection-width-twice` (Arithmetic.ProjectionChain):
--         2 (max ⟨u,q⟩ − min ⟨u,q⟩) = Σ |⟨u,eᵢ⟩|   over the vertices q of P;
--   * `hull-A` (Arithmetic.PolygonHullWidth): Σ |⟨u,eᵢ⟩| is the same for every
--     polygon Q with conv V_Q = conv L, in particular for any other walk
--     representing the same hull.
--
-- Scope. This is the geometric part of Eto, Lemma A.10
-- (https://hexagonmath.org/pdf/2612.04265v1#page=45): a hull polygon with a
-- rotation per direction. It states no price or cut law; see
-- reports/A10-client-blocker.md for the hypotheses of
-- Arithmetic.A10AllFinal6.a10-all⁺⁺ it does and does not discharge.
module Arithmetic.HullPolygonClient where

open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (SortedRotation; sorted-rotation)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon; hullPolygon-vertices)
open import Arithmetic.ParallelUnique using (A)
open import Arithmetic.PolygonHullWidth using (HullIncl; hull-A)
open import Arithmetic.ProjectionChain
  using (Vec; Polygon; edges; vertices; maxProj; minProj; projection-width-twice)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; _+_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym)

open Calc QPlane using (Conv)

-- Everything about the hull of a nonempty list that the A.10 argument uses.
record HullClient (L : List Vec) : Set where
  field
    rep      : HullRep L
    -- falling then rising projections, for every direction, on the one polygon
    rotation : ∀ u → SortedRotation (HullRep.poly rep) u
    -- 2 (max − min) = Σ |⟨u,eᵢ⟩|
    width    : ∀ u →
      let P = HullRep.poly rep ; p = HullRep.base rep in
      (maxProj P u p + - minProj P u p) + (maxProj P u p + - minProj P u p)
        ≡ A u (edges P)
    -- any polygon with the same hull has the same projected edge sum
    same-hull : ∀ {Q q} →
      (∀ {y} → Conv (∈L L) y → Conv (∈L (vertices q (edges Q))) y) →
      (∀ {y} → Conv (∈L (vertices q (edges Q))) y → Conv (∈L L) y) →
      ∀ u → A u (edges (HullRep.poly rep)) ≡ A u (edges Q)
    -- vertices are input points
    vertices-in : ∀ {v} →
      v ∈ vertices (HullRep.base rep) (edges (HullRep.poly rep)) → v ∈ L

hullClient : ∀ x L → HullClient (x ∷ L)
hullClient x L = record
  { rep       = R
  ; rotation  = λ u → sorted-rotation (HullRep.poly R) u
  ; width     = λ u → projection-width-twice (HullRep.poly R) u (HullRep.base R)
  ; same-hull = λ {Q} {q} LQ QL u →
      hull-A {HullRep.poly R} {HullRep.base R} {Q} {q}
        (λ c → LQ (HullRep.from R c)) (λ c → HullRep.to R (QL c)) u
  ; vertices-in = hullPolygon-vertices x L
  }
  where R = hullPolygon x L
