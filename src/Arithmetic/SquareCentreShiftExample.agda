{-# OPTIONS --safe --without-K #-}
-- Alphabet 1. The centre is the constant 1, the left factor is 3ε and the
-- right factor is 1. Degree 0 is 0 and degree 1 is 3.
module Arithmetic.SquareCentreShiftExample where

open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open import Arithmetic.SquareCentreShift +-*-commutativeRing

one : Weight (Fin 1 × Fin 1)
one = record
  { entry = λ _ → + 1
  ; inverse = λ _ → + 1
  ; *-inverse = λ _ → refl
  }

open Shift one (+ 1) (+ 1) (+ 3) (+ 1) 1 0

low : coeff shifted 0 ≡ + 0
low = refl

high : coeff shifted 1 ≡ + 3
high = refl
