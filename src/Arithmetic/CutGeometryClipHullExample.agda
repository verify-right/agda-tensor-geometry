{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.CutGeometryClipHull: the endpoints computed
-- through the clipped hull agree with those of Arithmetic.CutGeometryAuto
-- on the triangle and the pentagon of Arithmetic.CutGeometryAutoExample.
module Arithmetic.CutGeometryClipHullExample where

open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryAuto
open import Arithmetic.CutGeometryAutoExample
open import Arithmetic.CutGeometryClipHull
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

upper-ends-clip lower-ends-clip : AffineForm → AffineForm → List Point → Maybe (ℚ × ℚ)
upper-ends-clip π f V = endpoints π (Upper f (Hull (_∈ V))) (upper-piece-clip π f V)
lower-ends-clip π f V = endpoints π (Lower f (Hull (_∈ V))) (lower-piece-clip π f V)

triangle-agrees : (upper-ends-clip π f₁ triangle ≡ upper-ends π f₁ triangle)
                × (lower-ends-clip π f₁ triangle ≡ lower-ends π f₁ triangle)
triangle-agrees = refl , refl

pentagon-agrees : (upper-ends-clip π f₂ pentagon ≡ upper-ends π f₂ pentagon)
                × (lower-ends-clip π f₂ pentagon ≡ lower-ends π f₂ pentagon)
pentagon-agrees = refl , refl

pentagon-empty-agrees : upper-ends-clip π f₃ pentagon ≡ upper-ends π f₃ pentagon
pentagon-empty-agrees = refl
