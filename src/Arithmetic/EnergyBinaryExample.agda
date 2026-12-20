{-# OPTIONS --safe --without-K #-}
-- `energy-binary` and `energy-ones` checked by computation: a mixed
-- 0/1 2×2 matrix, an all-ones 3×4 matrix (energy 12), and both empty
-- shapes of the all-ones matrix (0 rows, 0 columns), where energy is
-- 0 on both sides trivially.
module Arithmetic.EnergyBinaryExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; 1ℤ)
import Data.Integer.Properties as Z
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.EnergyBinary
  using (Binary; entrySum; energy-binary; ones; ones-binary; energy-ones)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix)
open import Matrix.Frobenius R using (energy)

-- A = (1 0 / 1 1); entries are all 0 or 1, entry sum = 3 = energy A.
A : Matrix 2 2
A zero zero = 1ℤ
A zero (suc zero) = + 0
A (suc zero) zero = 1ℤ
A (suc zero) (suc zero) = 1ℤ

A-binary : Binary A
A-binary zero zero = inj₂ refl
A-binary zero (suc zero) = inj₁ refl
A-binary (suc zero) zero = inj₂ refl
A-binary (suc zero) (suc zero) = inj₂ refl

entry-sum-A : entrySum A ≡ + 3
entry-sum-A = refl

energy-A : energy A ≡ + 3
energy-A = refl

check-energy-binary : energy A ≡ entrySum A
check-energy-binary = energy-binary A A-binary

-- The all-ones 3×4 matrix has 12 entries, each squaring to itself.
check-ones-3x4 : energy (ones 3 4) ≡ + 12
check-ones-3x4 = refl

check-energy-ones-3x4 : energy (ones 3 4) ≡ + 12
check-energy-ones-3x4 = energy-ones 3 4

-- Empty shapes: the all-ones matrix with 0 rows or 0 columns has
-- energy 0, both by computation and by the general corollary.
check-ones-empty-rows : energy (ones 0 5) ≡ + 0
check-ones-empty-rows = refl

check-energy-ones-empty-rows : energy (ones 0 5) ≡ + 0
check-energy-ones-empty-rows = energy-ones 0 5

check-ones-empty-cols : energy (ones 5 0) ≡ + 0
check-ones-empty-cols = refl

check-energy-ones-empty-cols : energy (ones 5 0) ≡ + 0
check-energy-ones-empty-cols = energy-ones 5 0

check-ones-binary-empty : Binary (ones 0 5)
check-ones-binary-empty = ones-binary 0 5
