{-# OPTIONS --safe --without-K #-}
-- The triangle of Arithmetic.ClipHullExample cut by ⟨(1,0),·⟩ ≥ 1: both
-- crossing points are vertices of the closed cut-off walk.
module Arithmetic.ClipCutHullExample where

open import Arithmetic.ClipCutHull
open import Arithmetic.ClipDecomp
open import Arithmetic.ClipHull using (x₁; x₂)
open import Arithmetic.ClipPolygonExample using (cases)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (vertices; neg)
open import Data.List.Base using (_∷_; [] ; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (refl)

CrossingsOnCutWalk : ∀ {u c p D U} → ClipCases u c p D U → Set
CrossingsOnCutWalk (cut _ X) =
  (x₁ X ∈ vertices (x₁ X) (run X ++ neg (sumV (run X)) ∷ [])) ×
  (x₂ X ∈ vertices (x₁ X) (run X ++ neg (sumV (run X)) ∷ []))
CrossingsOnCutWalk _ = ⊤

crossings : ∀ {u c p D U} (k : ClipCases u c p D U) → CrossingsOnCutWalk k
crossings (cut _ X) = gen-cut X (inj₁ refl) , gen-cut X (inj₂ (inj₁ refl))
crossings (inside _ _) = tt
crossings (outside _ _) = tt

check = crossings cases
