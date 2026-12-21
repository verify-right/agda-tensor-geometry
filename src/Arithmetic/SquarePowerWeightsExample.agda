{-# OPTIONS --safe --without-K #-}
-- Signs on Fin 2. The product of the four entries
-- (+1) · (−1) · (+1) · (−1) is +1, both as two squares and as the fourth power.
module Arithmetic.SquarePowerWeightsExample where

open import Data.Integer.Base using (+_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight; entry)
open import Arithmetic.SquarePowerWeights +-*-commutativeRing

sign : Fin 2 → Data.Integer.Base.ℤ
sign zero       = + 1
sign (suc zero) = - (+ 1)

sign-inverse : ∀ ℓ → sign ℓ Data.Integer.Base.* sign ℓ ≡ + 1
sign-inverse zero       = refl
sign-inverse (suc zero) = refl

signWeight : Weight (Fin 2)
signWeight = record { entry = sign ; inverse = sign ; *-inverse = sign-inverse }

open import Arithmetic.SquareWeights +-*-commutativeRing using (entry)

a : Fin 2
a = zero {1}

b : Fin 2
b = suc (zero {0})

corner : entry (twoSquares signWeight) (paired {2} a b a b) ≡ + 1
corner = refl

fourth : entry (powerWeight signWeight 4) (join4 {2} a b a b) ≡ + 1
fourth = refl

same : entry (powerWeight signWeight 4) (forward {2} (paired {2} a b a b)) ≡ + 1
same = refl
