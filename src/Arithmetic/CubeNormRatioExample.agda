{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeNormRatioExample where

open import Data.Unit.Base using (tt)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _*_; _≤_)
open import Data.Rational.Properties using (_≤?_)
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Arithmetic.CubeNormRatio

-- x = 1 satisfies x² ≤ 2, hence x < 10/7 and 2 − x > 4/7.
one-sq : 1ℚ * 1ℚ ≤ 1ℚ + 1ℚ
one-sq = toWitness {a? = (1ℚ * 1ℚ) ≤? (1ℚ + 1ℚ)} tt

_ = sqrt-below {1ℚ} one-sq
_ = two-minus-sqrt {1ℚ} one-sq
