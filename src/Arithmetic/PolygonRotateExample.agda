{-# OPTIONS --safe --without-K #-}
-- The unit-square walk started at its lower-left corner, listed from the
-- edge (−1,0): rotating it gives the angular order of `squareP`.
module Arithmetic.PolygonRotateExample where

open import Arithmetic.PolygonNormalizeExample using (squareP)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.PolygonRotate
open import Arithmetic.ProjectionChain using (Vec; vertices; edges)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_)
open import Relation.Binary.PropositionalEquality using (refl)

c d : List Vec
c = (- 1ℚ , 0ℚ) ∷ (0ℚ , - 1ℚ) ∷ []
d = (1ℚ , 0ℚ) ∷ (0ℚ , 1ℚ) ∷ []

-- The walk c ++ d from (1,1) visits (0,1), (0,0), (1,0), (1,1) ...
-- and is mapped onto the vertices of squareP started at (1,1) + Σc = (0,0).
corner : (0ℚ , 0ℚ) ∈ vertices (1ℚ , 1ℚ) (c ++ d) → (0ℚ , 0ℚ) ∈ vertices (0ℚ , 0ℚ) (edges squareP)
corner = normalise-hull (1ℚ , 1ℚ) (c ++ d) c d squareP refl refl refl
