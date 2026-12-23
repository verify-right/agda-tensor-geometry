{-# OPTIONS --safe --without-K #-}
-- 𝔽₅ on `Fin 5`: arithmetic computes, and the structure feeds the finite-field linear algebra library.
module Arithmetic.FinPrimeFieldExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; toℕ)
open import Relation.Nullary.Decidable using (True; toWitness; fromWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

prime5 : Prime 5
prime5 = toWitness {a? = prime? 5} _

import Arithmetic.FinPrimeField 3 prime5 as F5
open F5 using (_⊕_; _⊗_; ⊖_; 𝟘; 𝟙; inverse; nontrivial)

two three four : Fin 5
two = F5.reduce 2
three = F5.reduce 3
four = F5.reduce 4

sum-example : three ⊕ four ≡ two
sum-example = refl

product-example : two ⊗ three ≡ 𝟙
product-example = refl

negation-example : ⊖ two ≡ three
negation-example = refl
