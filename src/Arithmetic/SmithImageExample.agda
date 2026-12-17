{-# OPTIONS --safe --without-K #-}
module Arithmetic.SmithImageExample where

open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (zero; suc)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
import Arithmetic.MatrixImage as M
open import Arithmetic.SmithImage 0 (from-yes (prime? 2)) using (smith-image)

private
  A : Matrix 2 2
  A zero zero = + 1
  A (suc zero) (suc zero) = + 4
  A _ _ = + 0

  -- Modulo 4 the second coordinate vanishes. Modulo 8 it takes two values.
  four : M.Count (+ 4) A 4
  four = smith-image 2 A

  sixteen : M.Count (+ 8) A 16
  sixteen = smith-image 3 A

  -- The first output is 2x + 4y and the second is zero.
  B : Matrix 2 3
  B zero zero = + 2
  B zero (suc zero) = + 4
  B _ _ = + 0

  even : M.Count (+ 8) B 4
  even = smith-image 3 B

import Arithmetic.MatrixFibre as F
import Arithmetic.SmithFibre 0 (from-yes (prime? 2)) as S

private
  -- In each case the result holds for every choice of input.
  mod-four : ∀ X → F.Fibre (+ 4) A X 4
  mod-four = S.smith-fibre 2 A

  mod-eight : ∀ X → F.Fibre (+ 8) A X 4
  mod-eight = S.smith-fibre 3 A

  rectangular : ∀ X → F.Fibre (+ 8) B X 128
  rectangular = S.smith-fibre 3 B

  no-rows : ∀ X → F.Fibre (+ 4) (O {0} {2}) X 16
  no-rows = S.smith-fibre 2 O

  no-columns : ∀ X → F.Fibre (+ 4) (O {2} {0}) X 1
  no-columns = S.smith-fibre 2 O
