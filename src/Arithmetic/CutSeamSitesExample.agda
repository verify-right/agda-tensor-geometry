{-# OPTIONS --safe --without-K #-}
-- Executable example for Arithmetic.CutSeamSites: the edge from (0,0) to
-- (0,2) is cut by y = 1 at the new site (0,1).
module Arithmetic.CutSeamSitesExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Arithmetic.CutSeamSites
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_)
open import Arithmetic.IntegerRational using (ι)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; _++_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

f : AffineForm
f = affine 0ℚ 1ℚ (- 1ℚ)

pts : Vec Point 2
pts = (0ℚ , 0ℚ) ∷ (0ℚ , ι (+ 2)) ∷ []

qs : Vec Point 1
qs = (0ℚ , 1ℚ) ∷ []

on-line : ∀ j → AffineForm.eval f (lookup qs j) ≡ 0ℚ
on-line zero = refl

-- The extended signs are ⊖, ⊕, 0s.
signs : map (signOf f) (pts ++ qs) ≡ ⊖ ∷ ⊕ ∷ 0s ∷ []
signs = refl

-- The new site is located by the seam mask at the seam point.
new-site : Located (pts ++ qs) (seam-mask pts qs) (0ℚ , 1ℚ)
new-site = located-seam pts qs zero

-- The signs of the extended list are the old signs followed by 0s.
extended : map (signOf f) (pts ++ qs) ≡ map (signOf f) pts ++ (0s ∷ [])
extended = seam-signs f pts qs on-line
