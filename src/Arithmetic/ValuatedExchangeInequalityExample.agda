{-# OPTIONS --safe --without-K #-}
-- p = 2, rows in ℤ²: a = (2,0), s = ((0,1)), B = ((1,0),(0,3)).
-- det(a,s) = 2 (valuation 1), det B = 3 (valuation 0); an exchange with total valuation ≤ 1 exists.
module Arithmetic.ValuatedExchangeInequalityExample where

open import Data.Nat.Primality using (prime[2])
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Determinant ZP.+-*-commutativeRing using (D; Row)
open import Arithmetic.ValuatedExchangeInequality 0 prime[2]
open import Arithmetic.IntegerValuation 0 prime[2] using (decompose)

row : ℤ → ℤ → Row 2
row x y fz = x
row x y (fs fz) = y

a : Row 2
a = row (+ 2) (+ 0)

s : Vec (Row 2) 1
s = row (+ 0) (+ 1) ∷ []

B : Vec (Row 2) 2
B = row (+ 1) (+ 0) ∷ row (+ 0) (+ 3) ∷ []

example = valuation-exchange s a B (decompose (D (a ∷ s)) (λ ())) (decompose (D B) (λ ()))
