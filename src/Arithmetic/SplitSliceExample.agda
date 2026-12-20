{-# OPTIONS --safe --without-K #-}
-- Two computed checks for Arithmetic.SplitSlice.
--
-- 1. slice-L on a perfect split (A = C = Y) sliced by a non-injective row
--    map that duplicates the single row.
-- 2. A concrete witness that energy strictly *increases* under a
--    repeated-index slice: slicing a 1×1 matrix of entries 3 into a 2×1
--    matrix by duplicating its row raises the Frobenius energy from 9 to
--    18. This is the promised counterexample to any claim that slicing
--    (with repeated indices) decreases, or preserves, energy.
module Arithmetic.SplitSliceExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (Fin; zero)
open import Data.Integer.Base using (ℤ; +_; _<_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (divides)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary.Decidable using (toWitness)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix)
open import Matrix.Frobenius R using (energy)
open import Integer.TwoError
open Split using (L)
open import Arithmetic.SplitSlice using (slice; sliceMatrix; slice-L)

-- The constant 1×1 matrix with entry 3, split perfectly against itself:
-- A = C = Y, so the high and low errors both vanish, for any divisor d.
Y : Matrix 1 1
Y _ _ = + 3

P : Split (+ 4) Y
P = split (λ _ _ → + 3) (λ _ _ → + 3) (λ _ _ → divides (+ 0) (sym (Z.*-zeroˡ (+ 4))))

-- Duplicate the single row twice; keep the single column.
ρ : Fin 2 → Fin 1
ρ _ = zero

γ : Fin 1 → Fin 1
γ = λ i → i

Q : Split (+ 4) (sliceMatrix ρ γ Y)
Q = slice ρ γ P

-- slice-L holds definitionally, for this non-injective ρ in particular.
_ : L Q zero zero ≡ sliceMatrix ρ γ (L P) zero zero
_ = slice-L ρ γ P zero zero

-- The original 1×1 matrix has energy 3² = 9.
_ : energy Y ≡ + 9
_ = refl

-- The sliced 2×1 matrix (the row duplicated) has energy 3²+3² = 18.
_ : energy (sliceMatrix ρ γ Y) ≡ + 18
_ = refl

-- Energy strictly increases under this repeated-index slice: 9 < 18.
-- Slicing with repeated indices is explicitly out of scope for any energy
-- bound; SplitSlice makes no such claim.
energy-increases : energy Y < energy (sliceMatrix ρ γ Y)
energy-increases = toWitness {a? = energy Y Z.<? energy (sliceMatrix ρ γ Y)} _
