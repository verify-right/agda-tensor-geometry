{-# OPTIONS --safe --without-K #-}
-- `energy-polarization` checked by computation on 2×2 integer matrices,
-- including Y = −X, where X − Y = 2X and the identity reads
-- energy (2X) + 2·tr (X·(−X)ᵀ) = 2·energy X, i.e. 4E − 2E = 2E.
module Arithmetic.EnergyPolarizationExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_; -[1+_]; -1ℤ; _+_; _*_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.EnergyScale using (scale)
open import Arithmetic.EnergyPolarization using (_-ᴹ_; energy-polarization)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix; _·_; _ᵀ; tr)
open import Matrix.Frobenius R using (energy)

-- X = (1 2 / 3 4), energy X = 30.
X : Matrix 2 2
X zero zero = + 1
X zero (suc zero) = + 2
X (suc zero) zero = + 3
X (suc zero) (suc zero) = + 4

-- Y = (2 0 / −1 1), energy Y = 6.
Y : Matrix 2 2
Y zero zero = + 2
Y zero (suc zero) = + 0
Y (suc zero) zero = -[1+ 0 ]
Y (suc zero) (suc zero) = + 1

-- X − Y = (−1 2 / 4 3), energy 30; tr (X·Yᵀ) = 2 + 0 − 3 + 4 = 3.
-- 30 + 2·3 = 36 = 30 + 6.
check-XY : energy (X -ᴹ Y) + + 2 * tr (X · Y ᵀ) ≡ + 36
check-XY = refl

check-XY-rhs : energy X + energy Y ≡ + 36
check-XY-rhs = refl

-- Y = −X: energy (X − (−X)) = energy (2X) = 120, tr (X·(−X)ᵀ) = −30,
-- 120 − 60 = 60 = 2·energy X.
minus-X : Matrix 2 2
minus-X = scale -1ℤ X

check-negation : energy (X -ᴹ minus-X) + + 2 * tr (X · minus-X ᵀ) ≡ + 60
check-negation = refl

check-negation-rhs : energy X + energy minus-X ≡ + 2 * energy X
check-negation-rhs = refl

check-negation-general :
  energy (X -ᴹ minus-X) + + 2 * tr (X · minus-X ᵀ) ≡ energy X + energy minus-X
check-negation-general = energy-polarization X minus-X

-- Empty shape: both sides are 0.
Empty : Matrix 0 3
Empty ()

check-empty : energy (Empty -ᴹ Empty) + + 2 * tr (Empty · Empty ᵀ) ≡ + 0
check-empty = refl
