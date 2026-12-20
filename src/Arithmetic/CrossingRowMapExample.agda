{-# OPTIONS --safe --without-K #-}
module Arithmetic.CrossingRowMapExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.Crossing +-*-commutativeSemiring
open import Arithmetic.CrossingRowMap +-*-commutativeSemiring

-- A row map that swaps the two first-wire indices.
swap : Fin 2 → Fin 2 → ℕ
swap zero zero = 0
swap zero (suc zero) = 1
swap (suc zero) zero = 1
swap (suc zero) (suc zero) = 0

-- A one-channel cut whose left factor distinguishes its two rows.
f : Cut 2 2 1
f = cut (λ i _ _ → value i) (λ _ _ _ → 1)
  where
  value : Fin 2 → ℕ
  value zero = 3
  value (suc zero) = 5

-- Pushing swap onto the first wire reads off the other row.
swapped : eval (row swap f) ((zero , zero) , zero , zero) ≡ 5
swapped = refl

-- The general law, instantiated here, computes the same value.
agrees : eval (row swap f) ((zero , zero) , zero , zero) ≡ 5
agrees = row-entry swap f zero zero zero zero
