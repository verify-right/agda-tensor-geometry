{-# OPTIONS --safe --without-K #-}
-- One label and one node, Q = Fin 1 and L = 1. The only centre pair has
-- degree 0. The restricted weight is 1 and its reciprocal is 1, so the
-- single matrix entry is the constant polynomial 1. Degree 1 lies past
-- maxDegree 1 = 0.
module Arithmetic.SquareCentreMapExample where

open import Data.Fin.Base using (Fin; zero; combine)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ; s≤s; z≤n)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open import Arithmetic.SquareCentrePolynomial +-*-commutativeRing using (maxDegree; module Centre)
open import Arithmetic.SquareCentreMap +-*-commutativeRing

one : Weight (ℕ × ℕ)
one = record
  { entry = λ _ → + 1
  ; inverse = λ _ → + 1
  ; *-inverse = λ _ → refl
  }

node : Fin 1 → ℤ
node _ = + 2

open Leg {q = 1} {L = 1} (restrict {1} one) node

bound : maxDegree 1 ≡ 0
bound = refl

formula : O zero (combine {1} {1} zero zero) ≡ Centre.centrePoly (restrict {1} one) (+ 2) (+ 2)
formula = decoded zero zero zero

constant : coeff (O zero zero) 0 ≡ + 1
constant = refl

past : coeff (O zero zero) 1 ≡ + 0
past = refl

above : coeff (O zero zero) 1 ≡ + 0
above = entry-bound zero zero 1 (s≤s z≤n)
