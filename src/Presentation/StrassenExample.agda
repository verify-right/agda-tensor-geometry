{-# OPTIONS --safe --without-K #-}
-- Strassen's scheme on integers, and on 2×2 blocks of 2×2 integer matrices (a noncommutative ring).
--
-- `strassen-correct` holds over any ring. Over `Mat 2` of ℤ it is the block step of the recursion costed
-- in `Algebra.RecursiveCost`: a 4×4 product by seven 2×2 products.
module Presentation.StrassenExample where

import Data.Integer.Properties as ZP
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
import Algebra.StrassenCorrect as SC
import Matrix.SquareRing as SQ

------------------------------------------------------------------------
-- Scalars

module Z = SC (CommutativeRing.ring ZP.+-*-commutativeRing)

x₀ y₀ : Z.M2
x₀ = Z.mat (+ 1) (+ 2) (+ 3) (+ 4)
y₀ = Z.mat (+ 5) (+ 6) (+ 7) (+ 8)

example : Z.strassen x₀ y₀ ≡ Z.mat (+ 19) (+ 22) (+ 43) (+ 50)
example = PE.refl

agrees : Z.strassen x₀ y₀ Z.≋ Z.standard x₀ y₀
agrees = Z.strassen-correct x₀ y₀

------------------------------------------------------------------------
-- Blocks: entries are 2×2 integer matrices, which do not commute

module B = SC (SQ.Mat ZP.+-*-commutativeRing 2)

-- the 4×4 matrices [[1,2,1,0],[3,4,0,1],[1,0,2,1],[0,1,3,4]] split into four 2×2 blocks, times themselves
blk : ℤ → ℤ → ℤ → ℤ → Fin 2 → Fin 2 → ℤ
blk p q r s zero zero = p
blk p q r s zero (suc _) = q
blk p q r s (suc _) zero = r
blk p q r s (suc _) (suc _) = s

X : B.M2
X = B.mat (blk (+ 1) (+ 2) (+ 3) (+ 4)) (blk (+ 1) (+ 0) (+ 0) (+ 1))
          (blk (+ 1) (+ 0) (+ 0) (+ 1)) (blk (+ 2) (+ 1) (+ 3) (+ 4))

-- the block theorem: seven block products give the same blocks as eight
blocks-agree : B.strassen X X B.≋ B.standard X X
blocks-agree = B.strassen-correct X X

-- blocks do not commute: for A = [[1,2],[3,4]] and B = [[1,0],[0,2]], entry (0,1) of A·B is 4 while that of
-- B·A is 2, so the proof cannot have used commutativity.
private
  open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (_·_)
  A Bm : Fin 2 → Fin 2 → ℤ
  A = blk (+ 1) (+ 2) (+ 3) (+ 4)
  Bm = blk (+ 1) (+ 0) (+ 0) (+ 2)

noncommuting : (A · Bm) zero (suc zero) ≡ + 4
noncommuting = PE.refl

noncommuting′ : (Bm · A) zero (suc zero) ≡ + 2
noncommuting′ = PE.refl
