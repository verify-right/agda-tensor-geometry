{-# OPTIONS --safe --without-K #-}
-- The closed walk (1,0), (-1,0), (0,1), (0,-1) has a sorted polygon with the
-- same four edges.
module Arithmetic.PolygonSortExample where

open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonSort
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

walk : List Vec
walk = (1ℚ , 0ℚ) ∷ (- 1ℚ , 0ℚ) ∷ (0ℚ , 1ℚ) ∷ (0ℚ , - 1ℚ) ∷ []

Q : Polygon
Q = proj₁ (sort-polygon walk refl)

-- `cmp` is abstract (Arithmetic.PolygonMerge), so the sorted order is not
-- evaluated here; the instance records that the sorted polygon has the four
-- edges of the walk.
Q-edges : edges Q ↭ dropZero walk
Q-edges = proj₂ (sort-polygon walk refl)
