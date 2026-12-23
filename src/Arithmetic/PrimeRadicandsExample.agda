{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.PrimeRadicands and Arithmetic.PrimeRoots.
--
-- The primes 2, 3, 5 are admissible radicands: no product of distinct ones
-- is a rational square, so K = ℚ[√5][√3][√2] is an ordered domain. It
-- contains √30 = √2 √3 √5 = root of 2·3·5 as a nonnegative element.
module Arithmetic.PrimeRadicandsExample where

open import Arithmetic.PrimeRadicands
open import Arithmetic.PrimeRoots
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.RadicalTowerOrder using (Good; tower; Level)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.ListAction using (product)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary.Decidable using (from-yes)

primes : List ℕ
primes = 5 ∷ 3 ∷ 2 ∷ []

prime-all : All Prime primes
prime-all = from-yes (prime? 5) ∷ from-yes (prime? 3) ∷ from-yes (prime? 2) ∷ []

distinct : Distinct primes
distinct = ((λ ()) ∷ (λ ()) ∷ []) , ((λ ()) ∷ []) , [] , tt

good : Good (map ℕ→ℚ primes)
good = good-primes primes distinct prime-all

-- 2·3·5 = 30 has a root in the tower.
root30 = roots-of primes good (2 ∷ 3 ∷ 5 ∷ []) (there (there (here refl)) ∷ there (here refl) ∷ here refl ∷ [])
