{-# OPTIONS --safe --without-K #-}
module Arithmetic.CoefficientSumExample where

open import Data.Integer.Base using (+_; _+_)
open import Data.List.Base using ([] ; _∷_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (Poly; coeff)
open import Arithmetic.CoefficientSum +-*-commutativeRing

empty : coeff (psum {ℕ.zero} (λ ())) 0 ≡ + 0
empty = refl

f : Fin 2 → Poly
f zero          = + 2 ∷ []
f (suc zero)    = + 3 ∷ []
f (suc (suc ()))

two : coeff (psum f) 0 ≡ + 5
two = refl

parts : coeff (psum f) 0 ≡ + 2 + (+ 3 + + 0)
parts = coeff-sum f 0
