{-# OPTIONS --safe --without-K #-}
-- The width |x| along the segment from (0,0) to (4,2). The split has
-- weights u = 1/4 on p and v = 3/4 on q, so the blend is (3, 3/2). The
-- two sub-widths are 3 and 1 and add to 4.
module Arithmetic.CutSiteHullExample where

open import Arithmetic.ConvexSplit using (Point; Split; split; module Blend)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutSiteHull
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _/_; mkℚ)
import Data.Rational.Properties as Q
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  x-form : AffineForm
  x-form = affine 1ℚ 0ℚ 0ℚ

  s : Split (+ 1 / 1) (+ 3 / 1)
  s = split _ _ (Q.nonNegative⁻¹ _) (Q.nonNegative⁻¹ _)

  p q : Point
  p = 0ℚ , 0ℚ
  q = + 4 / 1 , + 2 / 1

-- The widths of the two pieces sum to the width of the whole segment.
pieces : affine-length x-form p (Blend.mix s p q)
       + affine-length x-form (Blend.mix s p q) q ≡ affine-length x-form p q
pieces = segment-sum (affine-laws x-form) s p q

-- Evaluation: the widths are 3 and 1.
near-value : affine-length x-form p (Blend.mix s p q) ≡ + 3 / 1
near-value = refl

far-value : affine-length x-form (Blend.mix s p q) q ≡ + 1 / 1
far-value = refl
