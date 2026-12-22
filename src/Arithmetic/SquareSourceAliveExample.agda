{-# OPTIONS --safe --without-K #-}
-- q = 2, L = 2 over ℕ, with C = [[0, 2], [3, 5]], node labels 0, 1, 0, 1.
-- C (suc zero) (suc zero) = 5 is apart from zero, so the source entry at the
-- packed index is apart from zero.
module Arithmetic.SquareSourceAliveExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Arithmetic.SquareSourceAlive +-*-commutativeSemiring as SourceAlive
open import Arithmetic.SquareSupplyRestriction +-*-commutativeSemiring as Restriction

open SourceAlive.At 2 2 using (index; entry)
open Restriction.At 2 2 using (source)

C : Fin 2 → Fin 2 → ℕ
C zero zero = 0
C zero (suc _) = 2
C (suc _) zero = 3
C (suc _) (suc _) = 5

h k : Fin 2
h = suc zero
k = suc zero

-- Independent node labels: ℓ₁ ≠ ℓ′, m ≠ m′.
ℓ₁ ℓ′ m m′ : Fin 2
ℓ₁ = zero
ℓ′ = suc zero
m  = zero
m′ = suc zero

-- The entry at that index is C h k = 5.
source-entry-value : source C (index h k ℓ₁ ℓ′ m m′) ≡ 5
source-entry-value = entry C h k ℓ₁ ℓ′ m m′
