{-# OPTIONS --safe --without-K #-}
-- The Smith pivots of [[2,0,0],[0,3,5]] have product 2: one is even, none is divisible by 3.
module Arithmetic.RankDropExample where

open import Data.Nat.Base using (ℕ; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (zero; suc)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (smith; Result)
open import Arithmetic.RankDrop using (pivotVec; prod; count; count-divides; index-prod)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  A : Matrix 2 3
  A zero zero = + 2
  A (suc zero) (suc zero) = + 3
  A (suc zero) (suc (suc zero)) = + 5
  A _ _ = + 0

  ds = pivotVec (Result.normal (smith A))

defect-2 : count 2 ds ≡ 1
defect-2 = refl

defect-3 : count 3 ds ≡ 0
defect-3 = refl

divides : 2 ^ count 2 ds ∣ prod ds
divides = count-divides 2 ds
