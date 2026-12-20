{-# OPTIONS --safe --without-K #-}
-- Executable instance of Arithmetic.SquareWeights over ℤ, using the two units {1, -1} on Fin 2.
module Arithmetic.SquareWeightsExample where

open import Data.Integer.Base using (ℤ; +_; -_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareWeights +-*-commutativeRing

sign : Fin 2 → ℤ
sign zero        = + 1
sign (suc zero)  = - (+ 1)

-- Each sign is its own inverse.
sign-inverse : ∀ ℓ → sign ℓ * sign ℓ ≡ + 1
sign-inverse zero        = refl
sign-inverse (suc zero)  = refl

signWeight : Weight (Fin 2)
signWeight = record { entry = sign ; inverse = sign ; *-inverse = sign-inverse }

-- The Kronecker square: four sign products on Fin 2 × Fin 2, each self-inverse.
signSquare : Weight (Fin 2 × Fin 2)
signSquare = signWeight ⊗w signWeight

_ : entry signSquare (zero , suc zero) ≡ - (+ 1)
_ = refl

-- Reindexed through `combine`, as `Matrix.KroneckerMinor` indexes A ⊗ B.
kronSign : Weight (Fin 4)
kronSign = kronWeight signWeight signWeight

_ : entry kronSign (combine {2} {2} (suc zero) (suc zero)) ≡ + 1
_ = refl

_ : entry kronSign (combine {2} {2} zero (suc zero)) ≡ - (+ 1)
_ = refl

_ : entry kronSign (combine {2} {2} (suc zero) (suc zero)) ≡ entry signWeight (suc zero) * entry signWeight (suc zero)
_ = refl
