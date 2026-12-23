{-# OPTIONS --safe --without-K #-}
-- Computed checks for Arithmetic.Orientation.
module Arithmetic.OrientationExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _<_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

o z : ℚ
o = (+ 1) / 1
z = 0ℚ

-- The standard basis triangle turns counterclockwise.
ccw-example : orient (z , z) (o , z) (z , o) ≡ o
ccw-example = refl

-- Reversing the triangle negates the orientation.
cw-example : orient (z , z) (z , o) (o , z) ≡ (-[1+ 0 ] / 1)
cw-example = refl

collinear-example : orient (z , z) (o , o) ((+ 2) / 1 , (+ 2) / 1) ≡ z
collinear-example = refl
