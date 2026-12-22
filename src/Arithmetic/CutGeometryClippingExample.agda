{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.CutGeometryClipping on the triangle of
-- Arithmetic.CutGeometryDualExample (cut y = 1): the point
-- (1/2, 3/2) = 3/4·C + 1/4·midpoint(A, B) lies in the upper piece of the
-- hull and therefore in the hull of the retained point C and the two
-- crossings.
module Arithmetic.CutGeometryClippingExample where

open import Arithmetic.ConvexSplit using (Point; split; module Blend)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryClip using (Gen⁺)
open import Arithmetic.CutGeometryClipping
open import Arithmetic.CutGeometryDualExample using (f; V′; A; B; C; ≤!)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (_/_)

mid : Point
mid = Blend.mix (split 1ℚ 1ℚ ≤! ≤!) A B

x : Point
x = Blend.mix (split ((+ 3) / 1) 1ℚ ≤! ≤!) C mid

hx : Hull (_∈ V′) x
hx = mix (split ((+ 3) / 1) 1ℚ ≤! ≤!) (gen (there (there (here refl))))
       (mix (split 1ℚ 1ℚ ≤! ≤!) (gen (here refl)) (gen (there (here refl))))
  where open import Relation.Binary.PropositionalEquality using (refl)

clipped : Hull (Gen⁺ f V′) x
clipped = clip f V′ (hx , ≤!)
