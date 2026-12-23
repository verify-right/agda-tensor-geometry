{-# OPTIONS --safe --without-K #-}
-- `matrix-driver` over F_2 for the 2x2 all-ones matrix (rank 1, 2 zeros among 4 points):
-- analytic rank ≤ 1/1 yields a certificate of length 1 for the two-leg tensor.
module Tensor.HalvingDriverMatrixExample where

open import Data.Nat.Base using (_≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (i; isField; inverse; nontrivial)
open import Tensor.BiasHalving using (ARankLE)
open import Tensor.PartitionRankFactor isField inverse nontrivial using (asTensor)
open import Tensor.HalvingDriverMatrix isField inverse nontrivial 2 2
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix)

ones : Matrix 2 2
ones _ _ = i

-- N^b ≤ q^a · Z^b: 4 ≤ 2 · 2.
bound : ARankLE 2 NN (Z ones) 1 1
bound = s≤s (s≤s (s≤s (s≤s z≤n)))

length : proj₁ (matrix-driver ones 1 1 bound) ≡ 1
length = refl
