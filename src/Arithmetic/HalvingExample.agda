{-# OPTIONS --safe --without-K #-}
-- 3/2 + 3/2 = 3, so 3/2 = (1/2) * 3.
module Arithmetic.HalvingExample where

open import Arithmetic.Halving using (ℚ-halve)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; _+_; _*_; ½)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

three-halves : (+ 3) / 2 ≡ ½ * ((+ 3) / 1)
three-halves = ℚ-halve refl
