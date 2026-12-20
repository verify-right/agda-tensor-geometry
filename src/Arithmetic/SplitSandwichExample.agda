{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.SplitSandwich`.
--
-- Modulus d = 4. The 2 × 2 matrix Y = [[5, 3], [−2, 7]] is split by
-- A = [[0, 0], [0, 4]] and C = [[4, 4], [−4, 8]], so G = [[4, 4], [−4, 4]] and
-- L = [[1, −1], [2, −1]].
--
-- Right action. The column N = [2, 1] gives Y·N = [13, 3], C·N = [12, 0],
-- G·N = [12, −4] and L·N = [1, 3].
--
-- Sandwich. With the row M = [1, −2], M·Y·N = 7, M·A·N = −8, M·G·N = 20
-- and M·L·N = −5; indeed 7 = −8 + 20 − 5 and 4 ∣ 20.
--
-- The tolerance is not transported. The row Y = [4, 5] with A = 0 and
-- C = [4, 4] has L = [0, 1], energies 1 and 41, and satisfies Within 1 0.
-- The column N = [5, −4] annihilates Y but not L: Y·N = 0 and L·N = −4, so
-- Within u v fails for every u; the check below takes u = 10.
module Arithmetic.SplitSandwichExample where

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
open import Arithmetic.SplitSandwich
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
-- The split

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

N : Matrix 2 1
N = column (+ 2) (+ 1)

------------------------------------------------------------------------
-- The right action

right-high : G (right N P) zero zero ≡ + 12
right-high = refl

right-high′ : G (right N P) (suc zero) zero ≡ -[1+ 3 ]
right-high′ = refl

right-low : L (right N P) zero zero ≡ + 1
right-low = refl

right-low′ : L (right N P) (suc zero) zero ≡ + 3
right-low′ = refl

------------------------------------------------------------------------
-- The two-sided action

sandwich-approximation : A (sandwich M N P) zero zero ≡ -[1+ 7 ]
sandwich-approximation = refl

sandwich-high : G (sandwich M N P) zero zero ≡ + 20
sandwich-high = refl

sandwich-low : L (sandwich M N P) zero zero ≡ -[1+ 4 ]
sandwich-low = refl

-- The general theorem at the single entry.
sandwich-formula : L (sandwich M N P) zero zero ≡ ((M · L P) · N) zero zero
sandwich-formula = sandwich-L M N P zero zero

------------------------------------------------------------------------
-- The tolerance is not transported

Y₁ : Matrix 1 2
Y₁ = row (+ 4) (+ 5)

P₁ : Split (+ 4) Y₁
P₁ = split (row (+ 0) (+ 0)) (row (+ 4) (+ 4)) multiple′
  where
  multiple′ : ∀ i j → _
  multiple′ zero zero = divides (+ 1) refl
  multiple′ zero (suc zero) = divides (+ 1) refl

N₁ : Matrix 2 1
N₁ = column (+ 5) -[1+ 3 ]

within : Within P₁ 1 0
within = from-yes (check P₁ 1 0)

not-within : ¬ Within (right N₁ P₁) 10 0
not-within = from-no (check (right N₁ P₁) 10 0)
