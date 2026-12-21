{-# OPTIONS --safe --without-K #-}
module Arithmetic.PlanarChordExample where

open import Arithmetic.PlanarChord using (between; fraction)
open import Data.Rational.Base using (0ℚ; 1ℚ; _+_; -_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  three = 1ℚ + (1ℚ + 1ℚ)

-- A third of the way from (0,0) to (3,-3).
one-third : between (fraction 2 1) (0ℚ , 0ℚ) (three , - three) ≡ (1ℚ , - 1ℚ)
one-third = refl

left : fraction 1 0 ≡ 0ℚ
left = refl

right : fraction 0 1 ≡ 1ℚ
right = refl
