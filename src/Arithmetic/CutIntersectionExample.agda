{-# OPTIONS --safe --without-K #-}
-- Executable instance of Arithmetic.CutIntersection.Cut: the line
-- f(x, y) = x + y - 1 separates p = (2, 0), with f(p) = 1 > 0, from
-- q = (0, -2), with f(q) = -3 < 0. Cut.on-line gives the f-value 0ℚ
-- at the blended point on the segment p-q, computed from the masses
-- a = -f(q) = 3 and b = f(p) = 1.
module Arithmetic.CutIntersectionExample where

open import Arithmetic.CutIntersection using (module Cut)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; -_; _/_; Positive; Negative)
import Data.Rational.Properties as Q
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- f(x, y) = x + y - 1
f : AffineForm
f = affine 1ℚ 1ℚ (- 1ℚ)

p q : Point
p = (+ 2) / 1 , 0ℚ
q = 0ℚ , - ((+ 2) / 1)

fp-value : AffineForm.eval f p ≡ 1ℚ
fp-value = refl

fq-value : AffineForm.eval f q ≡ - ((+ 3) / 1)
fq-value = refl

instance
  fp-pos : Positive (AffineForm.eval f p)
  fp-pos = _

  fq-neg : Negative (AffineForm.eval f q)
  fq-neg = _

fp>0 : 0ℚ < AffineForm.eval f p
fp>0 = Q.positive⁻¹ (AffineForm.eval f p)

fq<0 : AffineForm.eval f q < 0ℚ
fq<0 = Q.negative⁻¹ (AffineForm.eval f q)

open module C = Cut f {p} {q} fp>0 fq<0

-- The cut point has exact f-value zero.
cut-value : AffineForm.eval f C.cut ≡ 0ℚ
cut-value = C.on-line
