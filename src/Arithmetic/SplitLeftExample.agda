{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.SplitLeft`.
--
-- Modulus d = 4. The 2 × 2 matrix Y = [[5, 3], [−2, 7]] is split by
-- A = [[0, 0], [0, 4]] and C = [[4, 4], [−4, 8]], so G = [[4, 4], [−4, 4]] and
-- L = [[1, −1], [2, −1]]. The row M = [1, −2] gives M·Y = [9, −11],
-- M·A = [0, −8] and M·C = [12, −12], so the new high error is [12, −4] and
-- the new low error is [−3, 1] = M·L.
--
-- The tolerance is not transported. The column Y = [4, 5] with A = 0 and
-- C = [4, 4] has L = [0, 1], energies 1 and 41, and satisfies Within 1 0.
-- The row M = [5, −4] annihilates Y but not L: M·Y = 0 and M·L = −4, so
-- Within u v fails for every u; the check below takes u = 10.
module Arithmetic.SplitLeftExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (divides)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable using (from-yes; from-no)
open import Integer.TwoError using (Split; split; module Split)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Arithmetic.SplitLeft
open Split

------------------------------------------------------------------------
-- Matrices by entries

square : ℤ → ℤ → ℤ → ℤ → Matrix 2 2
square a b c e zero zero = a
square a b c e zero (suc zero) = b
square a b c e (suc zero) zero = c
square a b c e (suc zero) (suc zero) = e

row : ℤ → ℤ → Matrix 1 2
row a b zero zero = a
row a b zero (suc zero) = b

column : ℤ → ℤ → Matrix 2 1
column a b zero zero = a
column a b (suc zero) zero = b

------------------------------------------------------------------------
-- The left action and its two errors

Y : Matrix 2 2
Y = square (+ 5) (+ 3) -[1+ 1 ] (+ 7)

P : Split (+ 4) Y
P = split (square (+ 0) (+ 0) (+ 0) (+ 4)) (square (+ 4) (+ 4) -[1+ 3 ] (+ 8)) multiple′
  where
  multiple′ : ∀ i j → _
  multiple′ zero zero = divides (+ 1) refl
  multiple′ zero (suc zero) = divides (+ 1) refl
  multiple′ (suc zero) zero = divides -[1+ 0 ] refl
  multiple′ (suc zero) (suc zero) = divides (+ 1) refl

M : Matrix 1 2
M = row (+ 1) -[1+ 1 ]

high-left : G (left M P) zero zero ≡ + 12
high-left = refl

high-right : G (left M P) zero (suc zero) ≡ -[1+ 3 ]
high-right = refl

low-left : L (left M P) zero zero ≡ -[1+ 2 ]
low-left = refl

low-right : L (left M P) zero (suc zero) ≡ + 1
low-right = refl

-- The approximations are M·A and M·C by definition.
approximations : A (left M P) ≡ M · A P
approximations = refl

-- The general theorem at one entry.
low-formula : L (left M P) zero zero ≡ (M · L P) zero zero
low-formula = left-L M P zero zero

------------------------------------------------------------------------
-- The tolerance is not transported

Y₁ : Matrix 2 1
Y₁ = column (+ 4) (+ 5)

P₁ : Split (+ 4) Y₁
P₁ = split (column (+ 0) (+ 0)) (column (+ 4) (+ 4)) multiple′
  where
  multiple′ : ∀ i j → _
  multiple′ zero zero = divides (+ 1) refl
  multiple′ (suc zero) zero = divides (+ 1) refl

M₁ : Matrix 1 2
M₁ = row (+ 5) -[1+ 3 ]

within : Within P₁ 1 0
within = from-yes (check P₁ 1 0)

not-within : ¬ Within (left M₁ P₁) 10 0
not-within = from-no (check (left M₁ P₁) 10 0)
