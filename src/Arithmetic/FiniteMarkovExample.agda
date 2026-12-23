{-# OPTIONS --safe --without-K #-}
module Arithmetic.FiniteMarkovExample where

open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.FiniteAverage using (wdot)
open import Arithmetic.FiniteMarkov

-- Weights ½,½ and values 0,1 with B = ½: the tail {v > ½} has mass ½.
_ : tailMass ½ (½ ∷ ½ ∷ []) (0ℚ ∷ 1ℚ ∷ []) ≡ ½
_ = refl
