{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareSupplyTensor` over ℕ with q = 2, L = 1 and C = [[0, 2], [3, 5]].
-- Shared node labels and matching primary labels evaluate to C(h, k).
-- A mismatch of the a-primary labels evaluates to 0.
module Arithmetic.SquareSupplyTensorExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareSupplyTensor +-*-commutativeSemiring as Supply
open Supply.At 2 1 using (S)

C : Fin 2 → Fin 2 → ℕ
C zero zero = 0
C zero (suc _) = 2
C (suc _) zero = 3
C (suc _) (suc _) = 5

h : Fin 2
h = suc zero

k : Fin 2
k = zero

ℓ : Fin 1
ℓ = zero

-- Legs a and a′ carry (h, ℓ), legs b and b′ carry (k, ℓ), and O carries (ℓ, ℓ).
-- The entry is C(h, k) = 3.
matched : S C (combine h ℓ , combine h ℓ , combine k ℓ , combine k ℓ , combine ℓ ℓ , tt) ≡ 3
matched = refl

h′ : Fin 2
h′ = zero

-- The a-primary labels differ, so the entry is 0.
mismatch : S C (combine h ℓ , combine h′ ℓ , combine k ℓ , combine k ℓ , combine ℓ ℓ , tt) ≡ 0
mismatch = refl
