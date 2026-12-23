{-# OPTIONS --safe --without-K #-}
-- The triangle with edges (2,1), (−2,1), (0,−2) cut by ⟨(1,0),·⟩ ≥ 1
-- (Arithmetic.ClipPolygonExample), with the sorted rotation of
-- Arithmetic.ClipRotateSorted. `clipped-polygon` returns a polygon whose edges
-- are a rotation of the clipped walk.
module Arithmetic.ClipPolygonClippedExample where

open import Arithmetic.ClipDecomp
open import Arithmetic.ClipExit using (Walk)
open import Arithmetic.ClipPerimeter using (clipped)
open import Arithmetic.ClipPolygonClipped
open import Arithmetic.ClipPolygonExample using (triangle; n; m; u)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted
open import Arithmetic.ClipWalk using (walk-total)
open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionChain using (vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.ConvexCalculus
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (0ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open Calc QPlane using (Conv)

T : TOrderedRotation triangle u
T = t-ordered-rotation triangle u

private
  R = SortedRotation.base (TOrderedRotation.sorted T)

D U : List Vec
D = Rotation.D R
U = Rotation.U R

p₀ : Vec
p₀ = add (0ℚ , 0ℚ) (sumV (Rotation.c R))

W : Walk p₀ (D ++ U) p₀
W = walk-total p₀ (D ++ U)

cases : ClipCases u (n 1) p₀ D U
cases = clip-cases u (n 1) p₀ D U W (Rotation.falling R) (Rotation.rising R)

-- The polygon of the kept walk (the cut case; otherwise a placeholder).
polygon : (cs : ClipCases u (n 1) p₀ D U) → Set
polygon (cut _ X) = ∃ λ (Q : Polygon) → ∃ λ c → ∃ λ d → edges Q ≡ c ++ d × dropZero (clipped X) ≡ d ++ c
polygon _ = Polygon

polygon-of : ∀ cs → polygon cs
polygon-of (cut _ X) = clipped-polygon T X
polygon-of (inside _ _) = triangle
polygon-of (outside _ _) = triangle

example : polygon cases
example = polygon-of cases

-- The polygon has the same vertex hull as the clipped walk.
hull-statement : ClipCases u (n 1) p₀ D U → Set
hull-statement (cut _ X) = ∃ λ (Q : Polygon) → ∃ λ (q : Vec) → edges Q ↭ dropZero (clipped X) ×
  (∀ {x} → Conv (∈L (vertices p₀ (clipped X))) x → Conv (∈L (vertices q (edges Q))) x) ×
  (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (∈L (vertices p₀ (clipped X))) x)
hull-statement _ = Polygon

hull-of : ∀ cs → hull-statement cs
hull-of (cut _ X) = clipped-polygon-hull T X
hull-of (inside _ _) = triangle
hull-of (outside _ _) = triangle

hull-example : hull-statement cases
hull-example = hull-of cases
