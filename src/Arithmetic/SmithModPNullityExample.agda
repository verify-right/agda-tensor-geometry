{-# OPTIONS --safe --without-K #-}
-- diag(2, 6) is in Smith form with pivots 2 | 6. Modulo 3 only the pivot 6 vanishes, so the rank drops from 2 to 1.
module Arithmetic.SmithModPNullityExample where

open import Data.Nat.Primality using (Prime; prime?)
open import Data.Nat.Base using (_+_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Divisibility.Signed using (divides)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ZP
import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) as ZM
open import Integer.Smith using (Smith; no-rows; pivot)
open import Arithmetic.RankDrop using (pivotVec; count)

prime3 : Prime 3
prime3 = toWitness {a? = prime? 3} _

import Arithmetic.FinPrimeField 1 prime3 as F3
open import Arithmetic.SmithModPNullity 1 prime3
open import Arithmetic.ModPMatrix 1 prime3 using (reduce-matrix)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination F3.isCommutativeRing _≟_ F3.inverse using (module Solve)

A : ZM.Matrix 2 2
A zero zero = + 2
A zero (suc zero) = + 0
A (suc zero) zero = + 0
A (suc zero) (suc zero) = + 6

D₁ : ZM.Matrix 1 1
D₁ zero zero = + 6

D₂ : ZM.Matrix 0 0
D₂ ()

smith-A : Smith A
smith-A = pivot 1 D₁
  (λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl })
  (λ { zero zero → divides (+ 3) refl })
  (pivot 5 D₂ (λ { zero zero → refl }) (λ ()) (no-rows D₂))

rank-example : Solve.rank (reduce-matrix A) + 1 ≡ 2
rank-example = rank-diagonal smith-A
