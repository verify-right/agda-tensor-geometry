{-# OPTIONS --safe --without-K #-}
module Arithmetic.NoFiniteAverageExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_)
open import Arithmetic.ConvexSplit using (Point)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.NoFiniteAverage

-- Coordinate directions with weight 1: F(1,1) = 2, but ‖(1,1)‖² = 2 ≠ 4.
U : List (Point × ℚ)
U = ((1ℚ , 0ℚ) , 1ℚ) ∷ ((0ℚ , 1ℚ) , 1ℚ) ∷ []

_ : directional-average U (1ℚ , 1ℚ) ≡ 1ℚ + 1ℚ
_ = refl

_ = no-finite-average U
