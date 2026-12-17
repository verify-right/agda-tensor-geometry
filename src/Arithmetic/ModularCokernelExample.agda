{-# OPTIONS --safe --without-K #-}
module Arithmetic.ModularCokernelExample where

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (zero; suc)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (smith)
open import Relation.Binary.PropositionalEquality using (refl)
open import Arithmetic.ModularCokernel 0 (from-yes (prime? 2)) 3

private
  four : Matrix 1 1
  four _ _ = + 4

  line : Matrix 2 1
  line zero _ = + 2
  line (suc zero) _ = + 0

-- Modulo eight the first coordinate contributes two classes and
-- the unused second coordinate contributes eight.
line-classes : Cokernel line 16
line-classes = cokernel (smith line)

four-classes : Cokernel four 4
four-classes = full-cokernel (smith four) refl

-- Multiplication by sixteen vanishes at this precision.
composite-classes : Cokernel (four · four) 8
composite-classes = cokernel (smith (four · four))

composite-bound : 3 ≤ 4
composite-bound = truncated-subadditive {A = four} {B = four}
  (smith four) (smith four) (smith (four · four)) refl refl

empty-output : Cokernel (O {0} {2}) 1
empty-output = cokernel (smith (O {0} {2}))
