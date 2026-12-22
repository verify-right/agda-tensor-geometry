{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.CutGeometryCross: the crossing of the segment from
-- (0,2) to (4,0) with y = 1 has weights 1 and 1 and is the point (2,1).
module Arithmetic.CutGeometryCrossExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutGeometryCross
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

crossing : Point
crossing = proj₁ (exists-X {1ℚ} {1ℚ} (Q.nonNegative⁻¹ 1ℚ) (Q.nonNegative⁻¹ 1ℚ) ((+ 0) / 1 , (+ 2) / 1) ((+ 4) / 1 , 0ℚ))

check : crossing ≡ ((+ 2) / 1 , 1ℚ)
check = refl
