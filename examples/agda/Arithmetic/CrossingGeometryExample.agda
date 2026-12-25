{-# OPTIONS --safe --without-K #-}
-- Exact squared norms for t = s = 1, checked by refl on rationals.
module Arithmetic.CrossingGeometryExample where

open import Arithmetic.CrossingGeometry
open import Arithmetic.EuclidLength using (norm²)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; 1ℚ; 0ℚ; _+_; -_; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Orthogonal unit vectors: both squared norms equal t² + s² = 2.
orth₊ : norm² (comb 1ℚ (1ℚ , 0ℚ) 1ℚ (0ℚ , 1ℚ)) ≡ 2ℚ
orth₊ = refl

orth₋ : norm² (comb 1ℚ (1ℚ , 0ℚ) (- 1ℚ) (0ℚ , 1ℚ)) ≡ 2ℚ
orth₋ = refl

-- u = (3/5, 4/5), v = (1, 0): the squared norms are 16/5 and 4/5.
-- They sum to 4 = 2 (t² + s²); the larger one, 16/5, is at least 2.
skew₊ : norm² (comb 1ℚ (+ 3 / 5 , + 4 / 5) 1ℚ (1ℚ , 0ℚ)) ≡ (+ 16 / 5)
skew₊ = refl

skew₋ : norm² (comb 1ℚ (+ 3 / 5 , + 4 / 5) (- 1ℚ) (1ℚ , 0ℚ)) ≡ (+ 4 / 5)
skew₋ = refl
