{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.PlanarHullCollinear: a singleton, a repeated point
-- and a collinear triple. The hull of each is its extreme segment.
module Arithmetic.PlanarHullCollinearExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation using (orient; orient-same₁)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHull using (InHull; hull-point)
open import Arithmetic.PlanarHullCollinear
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary.Decidable using (toWitnessFalse)

-- Singleton: the only extreme pair is (p, p), and conv [p] = {p}.
single-collinear : ∀ p → Collinear (p ∷ [])
single-collinear p (here refl) (here refl) (here refl) = orient-same₁ p p

single-extreme : ∀ p → Σ Point λ a → Σ Point λ c → ExtremePair (p ∷ []) a c
single-extreme p = extreme-pair (single-collinear p) (here refl)

single-hull : ∀ p x → (InHull (p ∷ []) x → CollinearEdges (p ∷ []) x) × (CollinearEdges (p ∷ []) x → InHull (p ∷ []) x)
single-hull p x = hull⇔collinear-edges (single-collinear p) (here refl)

private
  q : ℕ → ℚ
  q n = (+ n) / 1

-- Repeated point: the same hull as the singleton.
repeated : List Point
repeated = (q 1 , q 2) ∷ (q 1 , q 2) ∷ []

repeated-collinear : Collinear repeated
repeated-collinear = ¬nc⇒collinear (toWitnessFalse {a? = nc? repeated} _)

repeated-hull : ∀ x → (InHull repeated x → CollinearEdges repeated x) × (CollinearEdges repeated x → InHull repeated x)
repeated-hull x = hull⇔collinear-edges repeated-collinear (here refl)

-- Collinear triple on the x-axis. The extreme pair is (0,0), (2,0).
triple : List Point
triple = (q 0 , q 0) ∷ (q 1 , q 0) ∷ (q 2 , q 0) ∷ []

triple-collinear : Collinear triple
triple-collinear = ¬nc⇒collinear (toWitnessFalse {a? = nc? triple} _)

triple-hull : ∀ x → (InHull triple x → CollinearEdges triple x) × (CollinearEdges triple x → InHull triple x)
triple-hull x = hull⇔collinear-edges triple-collinear (here refl)

-- The middle point is in the hull, hence on every extreme segment.
triple-mid : CollinearEdges triple (q 1 , q 0)
triple-mid = proj₁ (triple-hull _) (hull-point (there (here refl)))

-- Total statement: the decision `nc?` selects the collinear region.
triple-total : ∀ x → (InHull triple x → Edges triple x) × (Edges triple x → InHull triple x)
triple-total x = hull⇔edges-total {z₀ = q 0 , q 0} (here refl) x
