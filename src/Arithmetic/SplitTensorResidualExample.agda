{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.SplitTensorResidual`.
--
-- Modulus d = 4. The column Y = [5, 3] is split by A = [4, 0], C = [4, 4], so
-- G = [0, 4] and L = [1, −1]. The row Z = [7, −2] is split by A = [4, 0],
-- C = [8, −4], so G = [4, −4] and L = [−1, 2]. The 2 × 2 product Y ⊗ Z is
-- [[35, −10], [21, −6]], and `tensor` gives C ⊗ C = [[32, −16], [32, −16]] and
-- A ⊗ A = [[16, 0], [0, 0]]. Hence
--   L (tensor P Q) = [[3, 6], [−11, 10]]
--                  = L ⊗ Z [[7, −2], [−7, 2]] + C ⊗ L [[−4, 8], [−4, 8]],
--   G (tensor P Q) = [[16, −16], [32, −16]]
--                  = G ⊗ C [[0, 0], [32, −16]] + A ⊗ G [[16, −16], [0, 0]].
-- Replacing Z by C in the first term drops the cross term L ⊗ L
-- = [[−1, 2], [1, −2]]; at entry (0, 0) it would give 4 instead of 3.
module Arithmetic.SplitTensorResidualExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (divides)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Integer.TwoError using (Split; split; tensor; module Split)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Z.+-*-commutativeRing) using (Matrix; _⊗_)
open import Arithmetic.SplitTensorResidual
open Split

------------------------------------------------------------------------
-- Matrices by entries

column : ℤ → ℤ → Matrix 2 1
column a b zero zero = a
column a b (suc zero) zero = b

row : ℤ → ℤ → Matrix 1 2
row a b zero zero = a
row a b zero (suc zero) = b

------------------------------------------------------------------------
-- Two splits and their Kronecker product

Y : Matrix 2 1
Y = column (+ 5) (+ 3)

P : Split (+ 4) Y
P = split (column (+ 4) (+ 0)) (column (+ 4) (+ 4)) multiple′
  where
  multiple′ : ∀ i j → _
  multiple′ zero zero = divides (+ 0) refl
  multiple′ (suc zero) zero = divides (+ 1) refl

Z : Matrix 1 2
Z = row (+ 7) -[1+ 1 ]

Q : Split (+ 4) Z
Q = split (row (+ 4) (+ 0)) (row (+ 8) -[1+ 3 ]) multiple′
  where
  multiple′ : ∀ i j → _
  multiple′ zero zero = divides (+ 1) refl
  multiple′ zero (suc zero) = divides -[1+ 0 ] refl

T : Split (+ 4) (Y ⊗ Z)
T = tensor P Q

low : L T zero zero ≡ + 3
low = refl

low′ : L T (suc zero) zero ≡ -[1+ 10 ]
low′ = refl

high : G T zero zero ≡ + 16
high = refl

high′ : G T (suc zero) zero ≡ + 32
high′ = refl

-- The general theorems at one entry each; both terms of the low error are
-- nonzero at (1, 0).
low-formula : L T (suc zero) zero ≡ (L P ⊗ Z) (suc zero) zero + (C P ⊗ L Q) (suc zero) zero
low-formula = tensor-L P Q (suc zero) zero

high-formula : G T zero zero ≡ (G P ⊗ C Q) zero zero + (A P ⊗ G Q) zero zero
high-formula = tensor-G P Q zero zero

------------------------------------------------------------------------
-- The cross term L ⊗ L cannot be dropped

without-cross : L T zero zero ≢ (L P ⊗ C Q) zero zero + (C P ⊗ L Q) zero zero
without-cross ()
