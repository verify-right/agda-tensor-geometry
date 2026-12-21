{-# OPTIONS --safe --without-K #-}
-- One nonzero rational letter. Its fourth power keeps a reciprocal witness,
-- and its zeroth power is the unit weight.
module Arithmetic.SquareWeightUnitsExample where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _*_; ↥_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong)
open import Arithmetic.SquareWeights +-*-commutativeRing using (entry; inverse)
open import Arithmetic.SquarePowerWeights +-*-commutativeRing using (powerWeight; forward; paired)
open import Arithmetic.SquareWeightUnits

two : ℚ
two = + 2 / 1

two≢0 : two ≢ 0ℚ
two≢0 eq = clash (cong ↥_ eq)
  where
  clash : ↥ two ≡ ↥ 0ℚ → ⊥
  clash ()

e : Fin 1 → ℚ
e _ = two

nz : ∀ i → e i ≢ 0ℚ
nz _ = two≢0

letter : Fin 1
letter = zero

fourth : entry (powerWeight {1} (weight e nz) 4)
            (forward {1} (paired {1} letter letter letter letter))
          * witness e nz letter letter letter letter
        ≡ 1ℚ
fourth = preserved e nz letter letter letter letter

zeroth : entry (powerWeight {1} (weight e nz) 0) zero
       * inverse (powerWeight {1} (weight e nz) 0) zero
       ≡ 1ℚ
zeroth = at-zero e nz zero
