{-# OPTIONS --safe --without-K #-}
-- `energy-parallelogram` and `add-residual-bound` checked by computation on
-- small integer matrices and two-error splits.
module Arithmetic.EnergyParallelogramExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_; -[1+_]; _+_; _-_; _*_; _≤_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (divides)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.EnergyParallelogram
  using (_+ᴹ_; energy-parallelogram; energy-add-bound; add-residual-bound)
open import Integer.TwoError using (Split; split; add; module Split)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix)
open import Matrix.Frobenius R using (energy)
open Split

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

-- X + Y = (3 2 / 2 5), energy 42; X − Y = (−1 2 / 4 3), energy 30.
-- 42 + 30 = 72 = 2·(30+6).
check-sum : energy (X +ᴹ Y) ≡ + 42
check-sum = refl

check-parallelogram : energy (X +ᴹ Y) + energy (λ i j → X i j - Y i j) ≡ + 2 * (energy X + energy Y)
check-parallelogram = energy-parallelogram X Y

-- The bound 42 ≤ 72 holds with room to spare.
check-bound : energy (X +ᴹ Y) ≤ + 2 * (energy X + energy Y)
check-bound = energy-add-bound X Y

------------------------------------------------------------------------
-- Residual of a sum of two-error splits

private
  zero-diff : ∀ a → a - a ≡ + 0 * + 4
  zero-diff = solve-∀

-- A split of X at modulus 4 (every C is exact, so L = X − C = 0).
P : Split (+ 4) X
P = split X X (λ i j → divides (+ 0) (zero-diff (X i j)))

-- A split of Y at modulus 4, also with zero low error.
Q : Split (+ 4) Y
Q = split Y Y (λ i j → divides (+ 0) (zero-diff (Y i j)))

-- Both residuals vanish, so the combined residual is zero and the bound
-- 0 ≤ 2·(0+0) holds trivially.
check-residual-zero : energy (L (add P Q)) ≡ + 0
check-residual-zero = refl

check-residual-bound :
  energy (L (add P Q)) ≤ + 2 * (energy (L P) + energy (L Q))
check-residual-bound = add-residual-bound P Q

-- A nontrivial residual: split X at modulus 4 with the rounded-down
-- approximation (0 2 / 2 4), high error entirely in the (0,0) entry.
C′ : Matrix 2 2
C′ zero zero = + 0
C′ zero (suc zero) = + 2
C′ (suc zero) zero = + 2
C′ (suc zero) (suc zero) = + 4

A′ : Matrix 2 2
A′ = C′

P′ : Split (+ 4) X
P′ = split A′ C′ (λ i j → divides (+ 0) (zero-diff (C′ i j)))

-- L P′ = X − C′ = (1 0 / 1 0), energy (L P′) = 2.
check-residual′ : energy (L P′) ≡ + 2
check-residual′ = refl

-- Combined with Q's zero residual, the bound gives 2 ≤ 2·(2+0) = 4.
check-residual-bound′ :
  energy (L (add P′ Q)) ≤ + 2 * (energy (L P′) + energy (L Q))
check-residual-bound′ = add-residual-bound P′ Q
