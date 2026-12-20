{-# OPTIONS --safe --without-K #-}
-- `energy-scale` checked by computation: t = -2 on a 2×2 matrix, and
-- both empty shapes (0 rows, 0 columns), where energy is 0 on both
-- sides trivially.
module Arithmetic.EnergyScaleExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _*_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.EnergyScale using (scale; energy-scale)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix)
open import Matrix.Frobenius R using (energy)

-- A = (1 2 / 3 4); energy A = 1² + 2² + 3² + 4² = 30.
A : Matrix 2 2
A zero zero = + 1
A zero (suc zero) = + 2
A (suc zero) zero = + 3
A (suc zero) (suc zero) = + 4

energy-A : energy A ≡ + 30
energy-A = refl

-- t = -2; energy(t·A) = t²·energy A = 4·30 = 120.
check-scale : energy (scale -[1+ 1 ] A) ≡ + 120
check-scale = refl

check-scale-general : energy (scale -[1+ 1 ] A) ≡ (-[1+ 1 ] * -[1+ 1 ]) * energy A
check-scale-general = energy-scale -[1+ 1 ] A

-- Empty shape: 0 rows. energy is 0 on both sides, trivially.
Empty-rows : Matrix 0 3
Empty-rows ()

empty-rows-energy : energy Empty-rows ≡ + 0
empty-rows-energy = refl

empty-rows-scale : energy (scale -[1+ 1 ] Empty-rows) ≡ + 0
empty-rows-scale = refl

empty-rows-check : energy (scale -[1+ 1 ] Empty-rows) ≡ (-[1+ 1 ] * -[1+ 1 ]) * energy Empty-rows
empty-rows-check = energy-scale -[1+ 1 ] Empty-rows

-- Empty shape: 0 columns.
Empty-cols : Matrix 3 0
Empty-cols _ ()

empty-cols-check : energy (scale -[1+ 1 ] Empty-cols) ≡ (-[1+ 1 ] * -[1+ 1 ]) * energy Empty-cols
empty-cols-check = energy-scale -[1+ 1 ] Empty-cols
