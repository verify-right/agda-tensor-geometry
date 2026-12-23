{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.PrimeSet: the lists [2,3], [3,5], [2] are covered
-- by the distinct primes {5,3,2}.
module Arithmetic.PrimeSetExample where

open import Arithmetic.PrimeSet
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime; prime?)
open import Relation.Nullary.Decidable using (from-yes)

p2 : Prime 2
p2 = from-yes (prime? 2)
p3 : Prime 3
p3 = from-yes (prime? 3)
p5 : Prime 5
p5 = from-yes (prime? 5)

needs : List (List ℕ)
needs = (2 ∷ 3 ∷ []) ∷ (3 ∷ 5 ∷ []) ∷ (2 ∷ []) ∷ []

C : Collected needs
C = collect needs ((p2 ∷ p3 ∷ []) ∷ (p3 ∷ p5 ∷ []) ∷ (p2 ∷ []) ∷ [])

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The computed list of primes.
primes-are : Collected.primes C ≡ 5 ∷ 3 ∷ 2 ∷ []
primes-are = refl
