{-# OPTIONS --safe --without-K #-}
-- Computed checks for Arithmetic.PolygonSupport on the unit square of
-- Arithmetic.ProjectionChainExample. For u = (1,1) the edge projections
-- are 1, 1, −1, −1, so z(u) = 2, the width of the square in that direction.
module Arithmetic.PolygonSupportExample where

open import Arithmetic.PolygonSupport
open import Arithmetic.ProjectionChain
open import Arithmetic.ProjectionChainExample
open import Data.List.Base using (map; length)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _-_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

z-square : posSum (map (dot (one , one)) (edges square)) ≡ two
z-square = refl

width-square : maxProj square (one , one) (zero , zero) - minProj square (one , one) (zero , zero) ≡ two
width-square = width-posSum square (one , one) (zero , zero)

-- The zonogon of the square has 2⁴ = 16 subset sums (with repetitions).
sixteen : length (subsetSums (edges square)) ≡ 16
sixteen = refl
