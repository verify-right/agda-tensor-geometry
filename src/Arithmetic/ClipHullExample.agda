{-# OPTIONS --safe --without-K #-}
-- The triangle with edges (2,1), (−2,1), (0,−2) cut by ⟨(1,0),·⟩ ≥ 1
-- (Arithmetic.ClipPolygonExample): both crossing points are vertices of the
-- clipped walk.
module Arithmetic.ClipHullExample where

open import Arithmetic.ClipDecomp
open import Arithmetic.ClipHull
open import Arithmetic.ClipPerimeter using (clipped)
open import Arithmetic.ClipPolygon
open import Arithmetic.ClipPolygonExample
open import Arithmetic.ClipRotate using (Rotation; rotation)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ)
open import Data.Sum.Base using (inj₂; inj₁)
open import Data.Unit.Base using (⊤; tt)
open import Arithmetic.ProjectionChain using (vertices)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Both crossing points are vertices of the clipped walk.
CrossingsOnWalk : ClipCases u (n 1) (start triangle u origin)
          (Rotation.D (rotation triangle u)) (Rotation.U (rotation triangle u)) → Set
CrossingsOnWalk (cut _ X) = (x₁ X ∈ vertices (start triangle u origin) (clipped X)) × (x₂ X ∈ vertices (start triangle u origin) (clipped X))
CrossingsOnWalk _ = ⊤

crossings-on-walk : ∀ c → CrossingsOnWalk c
crossings-on-walk (cut _ X) = gen-clipped X (inj₂ (inj₁ refl)) , gen-clipped X (inj₂ (inj₂ refl))
crossings-on-walk (inside _ _) = tt
crossings-on-walk (outside _ _) = tt

check : CrossingsOnWalk cases
check = crossings-on-walk cases
