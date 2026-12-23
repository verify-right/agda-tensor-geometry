{-# OPTIONS --safe --without-K #-}
-- The triangle of Arithmetic.ClipPolygonClippedExample cut by ⟨(1,0),·⟩ ≥ 1.
-- `cut-polygon` returns a polygon whose edges are a rotation of the cut-off
-- walk closed by its chord.
module Arithmetic.ClipPolygonCutExample where

open import Arithmetic.ClipDecomp
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipPolygonClippedExample using (T; D; U; p₀; cases)
open import Arithmetic.ClipPolygonCut
open import Arithmetic.ClipPolygonExample using (triangle; u; n)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; neg; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.ConvexCalculus
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Arithmetic.ConvexSplit using (Point)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_)

open Calc QPlane using (Conv)

polygon : ClipCases u (n 1) p₀ D U → Set
polygon (cut _ X) = ∃ λ (Q : Polygon) → ∃ λ c → ∃ λ d →
  edges Q ≡ c ++ d × dropZero (run X ++ neg (sumV (run X)) ∷ []) ≡ d ++ c
polygon _ = Polygon

polygon-of : ∀ cs → polygon cs
polygon-of (cut _ X) = cut-polygon T X
polygon-of (inside _ _) = triangle
polygon-of (outside _ _) = triangle

example : polygon cases
example = polygon-of cases

-- The polygon has the same vertex hull as the closed cut-off walk.
hull-statement : ClipCases u (n 1) p₀ D U → Set
hull-statement (cut _ X) = ∃ λ (Q : Polygon) → ∃ λ (q : Vec) → edges Q ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) ×
  (∀ {x} → Conv (∈L (vertices p₀ (run X ++ neg (sumV (run X)) ∷ []))) x → Conv (∈L (vertices q (edges Q))) x) ×
  (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (∈L (vertices p₀ (run X ++ neg (sumV (run X)) ∷ []))) x)
hull-statement _ = Polygon

hull-of : ∀ cs → hull-statement cs
hull-of (cut _ X) = cut-polygon-hull T X p₀
hull-of (inside _ _) = triangle
hull-of (outside _ _) = triangle

hull-example : hull-statement cases
hull-example = hull-of cases
