{-# OPTIONS --safe --without-K #-}
-- The planar hull of a finite list is the intersection of its supporting
-- edge half-planes.
--
-- For p, q ∈ Z say that the edge p→q supports Z when orient p q z ≥ 0 for every
-- z ∈ Z, that is, Z lies in the closed left half-plane of the line pq.
--
-- Theorem `hull⇔edges`. Let Z be a finite list of rational points that are not
-- all collinear. Then x ∈ conv Z iff orient p q x ≥ 0 for every supporting
-- edge p→q of Z.
--   (⇒) `hull⊆edges`: Arithmetic.HullHalfPlane.hull-left.
--   (⇐) `edges⊆hull`: x ∉ conv Z is decidable (Arithmetic.PlanarHullDec); if
--       it held, Arithmetic.PlanarEdgeSeparation.edge-separation gives a
--       supporting edge with x strictly to its right.
--
-- The hypothesis cannot be dropped. For Z = {(0,0),(1,0)} and x = (2,0) every
-- edge through two points of Z has orient = 0 on the whole line, so x satisfies
-- every edge inequality but is not in the segment. A singleton behaves the same
-- way (no edge exists). For collinear Z the hull is cut out by the two
-- edge half-planes together with the end-point inequalities
-- dot (q−p) x ≤ max, dot (p−q) x ≤ max, which are not edge half-planes.
-- Source: standard facts on polytope H-representations, e.g. Ziegler,
-- Lectures on Polytopes, Thm 1.1 and Ch. 2.
module Arithmetic.PlanarHullEdges where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.HullHalfPlane using (hull-left)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear; EdgeWitness; edge-separation)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarHullDec using (dec)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (0ℚ; _≤_)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable using (Dec; yes; no)

Supports : List Point → Point → Point → Set
Supports Z p q = ∀ {z} → z ∈ Z → 0ℚ ≤ orient p q z

-- x lies in the left half-plane of every supporting edge of Z.
InEdgeHalfPlanes : List Point → Point → Set
InEdgeHalfPlanes Z x = ∀ {p q} → p ∈ Z → q ∈ Z → Supports Z p q → 0ℚ ≤ orient p q x

hull⊆edges : ∀ {Z x} → InHull Z x → InEdgeHalfPlanes Z x
hull⊆edges h {p} {q} _ _ sup = hull-left p q sup h

edges⊆hull : ∀ {Z x} → NonCollinear Z → InEdgeHalfPlanes Z x → InHull Z x
edges⊆hull {Z} {x} nc h = go (dec Z x)
  where
  go : Dec (InHull Z x) → InHull Z x
  go (yes ih) = ih
  go (no ¬ih) = absurd (edge-separation nc ¬ih)
    where
    absurd : EdgeWitness Z x → InHull Z x
    absurd (p , q , p∈ , q∈ , sup , neg) = ⊥-elim (Q.≤⇒≯ (h p∈ q∈ sup) neg)

hull⇔edges : ∀ {Z x} → NonCollinear Z → (InHull Z x → InEdgeHalfPlanes Z x) × (InEdgeHalfPlanes Z x → InHull Z x)
hull⇔edges nc = hull⊆edges , edges⊆hull nc
