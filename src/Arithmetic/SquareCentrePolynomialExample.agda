{-# OPTIONS --safe --without-K #-}
-- One label, Q = Fin 1. The only pair is (0, 0), of degree 0, and the
-- reciprocal of 1 is 1, so the centre polynomial is the constant 1.
module Arithmetic.SquareCentrePolynomialExample where

open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (_<_; s≤s; z≤n)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open import Arithmetic.SquareCentrePolynomial +-*-commutativeRing

w : Weight (Fin 1 × Fin 1)
w = record { entry = λ _ → + 1 ; inverse = λ _ → + 1 ; *-inverse = λ _ → refl }

open Centre w (+ 2) (+ 3)

bound : maxDegree 1 ≡ 0
bound = refl

constant : coeff centrePoly 0 ≡ + 1
constant = refl

next : coeff centrePoly 1 ≡ + 0
next = refl

above : coeff centrePoly 1 ≡ + 0
above = vanishes 1 (s≤s z≤n)
