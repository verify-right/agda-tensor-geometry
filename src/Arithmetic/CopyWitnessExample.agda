{-# OPTIONS --safe --without-K #-}
module Arithmetic.CopyWitnessExample where

-- Two letters, two paired sites, one spectator. Changing g alone
-- leaves the input unchanged but breaks the first output equality.
open import Arithmetic.CopyWitness 1 1 1 using (X; Y)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Rational.Base using (0ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

input : X (zero , tt) (suc zero , zero , zero , tt) ≡ 1ℚ
input = refl

copied : Y (zero , tt) (zero , zero , zero , tt) ≡ 1ℚ
copied = refl

rejected : Y (zero , tt) (suc zero , zero , zero , tt) ≡ 0ℚ
rejected = refl
