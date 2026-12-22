{-# OPTIONS --safe --without-K #-}
-- On Fin 2 the second node pair is zero and one. Those indices differ, so
-- the supply entry at a centre index is 0. The centre matrix is zero and
-- the primary labels match.
module Arithmetic.SquareSupplyNodeOffExample where

open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≢_; _≡_)
open import Algebra.Bundles using (module CommutativeSemiring)
open CommutativeSemiring +-*-commutativeSemiring using (semiring)
open import Matrix.Base semiring using (Matrix)
open import Arithmetic.SquareWireSupply semiring using (supply-entry)
open import Arithmetic.SquareSupplyNodeOff semiring

C : Matrix 2 2
C _ _ = 0

h : Fin 2
h = zero {1}

k : Fin 2
k = zero {1}

ℓ : Fin 2
ℓ = zero {1}

m : Fin 2
m = zero {1}

m′ : Fin 2
m′ = suc (zero {0})

ℓ₀ : Fin 2
ℓ₀ = zero {1}

m₀ : Fin 2
m₀ = zero {1}

distinct : m ≢ m′
distinct ()

off : supply-entry C h h k k ℓ ℓ m m′ ℓ₀ m₀ ≡ 0
off = supply-node-off-right C h h k k ℓ ℓ distinct ℓ₀ m₀
