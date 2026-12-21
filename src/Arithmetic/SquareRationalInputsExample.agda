{-# OPTIONS --safe --without-K #-}
-- n = 0. The node list is the single rational 1, and the centre index
-- is 0. The one-by-one matrix entry is 2, which is not zero. The weight
-- reads 2 at label (0, 0). The product of that entry and its reciprocal
-- is 1ℚ.
module Arithmetic.SquareRationalInputsExample where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (length)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _*_; ↥_; 1/_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Arithmetic.SquareWeights +-*-commutativeRing using (entry; inverse)
open import Arithmetic.SquareRationalInputs

two : ℚ
two = + 2 / 1

two≢0 : two ≢ 0ℚ
two≢0 eq = clash (cong ↥_ eq)
  where
  clash : ↥ two ≡ ↥ 0ℚ → ⊥
  clash ()

C : Fin 1 → Fin 1 → ℚ
C _ _ = two

nz : ∀ i j → C i j ≢ 0ℚ
nz _ _ = two≢0

open Inputs 0 C nz

-- Length 4·0+1 and centre index 2·0, from SquareNodeWeights.
one-node : length as ≡ 1
one-node = length≡

at-centre : toℕ centre ≡ 0
at-centre = centre≡

-- The only node value is 1.
node-value : value centre ≡ 1ℚ
node-value = refl

-- The matrix entry is the nonzero rational 2.
at-two : entry w (0 , 0) ≡ two
at-two = refl

at-reciprocal : inverse w (0 , 0) ≡ 1/ two
at-reciprocal = refl

product : entry w (0 , 0) * inverse w (0 , 0) ≡ 1ℚ
product = refl

-- 1 is not strictly below q = 1.
outside : entry w (1 , 0) ≡ 1ℚ
outside = refl
