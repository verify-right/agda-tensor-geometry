{-# OPTIONS --safe --without-K #-}
-- `energy-identity` and `energy-⊗-identity` checked by computation,
-- including the empty identity I₀ and a 2×3 integer matrix J.
module Arithmetic.EnergyIdentityExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_; -[1+_]; _*_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.EnergyIdentity using (energy-identity; energy-⊗-identity)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix; I; _⊗_)
open import Matrix.Frobenius R using (energy)

-- energy I₀ = 0 and energy I₃ = 3, by evaluation.
energy-I₀ : energy (I {0}) ≡ + 0
energy-I₀ = refl

energy-I₃ : energy (I {3}) ≡ + 3
energy-I₃ = refl

energy-I₃-general : energy (I {3}) ≡ + 3
energy-I₃-general = energy-identity 3

-- J = (1 -2 0 / 3 0 -1); energy J = 1 + 4 + 0 + 9 + 0 + 1 = 15.
J : Matrix 2 3
J zero zero = + 1
J zero (suc zero) = -[1+ 1 ]
J zero (suc (suc zero)) = + 0
J (suc zero) zero = + 3
J (suc zero) (suc zero) = + 0
J (suc zero) (suc (suc zero)) = -[1+ 0 ]

energy-J : energy J ≡ + 15
energy-J = refl

-- J ⊗ I₂ is 4×6 with two copies of each entry of J; energy 30.
check-⊗-I₂ : energy (J ⊗ I {2}) ≡ + 30
check-⊗-I₂ = refl

check-⊗-I₂-general : energy (J ⊗ I {2}) ≡ energy J * + 2
check-⊗-I₂-general = energy-⊗-identity J 2

-- r = 0: J ⊗ I₀ has no rows, so its energy is 0 = energy J · 0.
check-⊗-I₀ : energy (J ⊗ I {0}) ≡ + 0
check-⊗-I₀ = refl
