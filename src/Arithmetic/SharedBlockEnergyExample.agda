{-# OPTIONS --safe --without-K #-}
-- `energy-ones-⊗-identity` and `energy-ones-⊗-identity-power` checked
-- by computation on a 2×3 all-ones block shared over r = 2 channels:
-- energy (ones 2 3 ⊗ I₂) = 2·3·2 = 12, and its squared Kronecker power
-- has energy 12² = 144.
module Arithmetic.SharedBlockEnergyExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SharedBlockEnergy
  using (energy-ones-⊗-identity; energy-ones-⊗-identity-power)
open import Arithmetic.EnergyBinary using (ones)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Algebra.Properties.Semiring.Exp (CommutativeSemiring.semiring R) using (_^_)
open import Matrix.Kronecker R using (I; _⊗_; power)
open import Matrix.Frobenius R using (energy)

-- The 2×3 all-ones block, repeated identically across 2 channels,
-- has 2·3·2 = 12 nonzero entries.
check-shared-block : energy (ones 2 3 ⊗ I {2}) ≡ + 12
check-shared-block = refl

check-energy-ones-⊗-identity : energy (ones 2 3 ⊗ I {2}) ≡ + 12
check-energy-ones-⊗-identity = energy-ones-⊗-identity 2 3 2

-- Its squared Kronecker power has energy 12² = 144.
check-shared-block-power : energy (power 2 (ones 2 3 ⊗ I {2})) ≡ (+ 12) ^ 2
check-shared-block-power = energy-ones-⊗-identity-power 2 3 2 2
