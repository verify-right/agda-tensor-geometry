{-# OPTIONS --safe --without-K #-}
-- Arithmetic.ClipWidthPolygons.width-perm on the triangle of
-- Arithmetic.ClipPolygonExample with the ℓ¹ length: the width is half the
-- taxicab perimeter 8.
module Arithmetic.ClipWidthPolygonsExample where

open import Arithmetic.ClipPolygonExample using (triangle; n)
open import Arithmetic.ClipWidthPolygons
open import Arithmetic.Halving using (ℚ-distrib)
open import Arithmetic.L1Length
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.PolygonPerimeter using (Per; module Width)
open import Arithmetic.PolygonWidth using (width; perF-Per)
open import Arithmetic.ProjectionChain using (edges)
open import Data.List.Relation.Binary.Permutation.Propositional using (refl)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; ∣_∣; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

private
  ℓ : ℚ × ℚ → ℚ
  ℓ (x , y) = ∣ x ∣ + ∣ y ∣

triangle-width : width ℚ-group ℓ¹ ℚ-scaling ℚ-distrib ℓ (λ e → refl) triangle ≡ n 4
triangle-width = trans (width-perm ℚ-group ℓ¹ ℚ-scaling ℚ-distrib ℓ¹-homogeneous ℓ (λ e → refl) ℓ¹-total triangle refl
  (perF-Per ℚ-group ℓ¹ ℚ-scaling ℚ-distrib ℓ (λ e → refl) (edges triangle))) refl
