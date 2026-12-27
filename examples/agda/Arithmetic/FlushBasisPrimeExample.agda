{-# OPTIONS --safe --without-K #-}
-- Scalar supply of `Arithmetic.FlushBasisPrime` over 𝔽₅ with d = 3 and two nonzero blocks (c₊ = 2 < 5).
-- The supply is the list 0, 1, 2 of 𝔽₅; it computes. The flush itself is cross-checked in
-- examples/python/ar7_flush_prime_two_block.py; no Blocks record is built here.
module Arithmetic.FlushBasisPrimeExample where

import Data.Nat.Base as ℕ
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (proj₁)
open import Level using (0ℓ)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Module.Bundles using (LeftModule; Module)

prime5 : Prime 5
prime5 = toWitness {a? = prime? 5} _

import Arithmetic.FlushBasisPrime 3 prime5 as P5
open import Algebra.PointwiseModule P5.𝔽 (Fin 3) using (pointwise)

open import Algebra.Bundles using (CommutativeRing)

A : LeftModule (CommutativeRing.ring P5.𝔽) 0ℓ 0ℓ
A = Module.leftModule pointwise

-- c₊ = 2 < 5 = p: three distinct scalars, the first three elements of 𝔽₅.
2<5 : 2 ℕ.< 5
2<5 = s≤s (s≤s (s≤s z≤n))

ray : (Fin 3 → Fin 5) → Fin 5 → (Fin 3 → Fin 5) → (Fin 3 → Fin 5)
ray v s w = v

supply = P5.prime-supply 3 A {2} 2<5 ray

scalar₀ : proj₁ supply zero ≡ zero
scalar₀ = refl

scalar₂ : proj₁ supply (suc (suc zero)) ≡ suc (suc zero)
scalar₂ = refl
