{-# OPTIONS --safe --without-K #-}
-- `PR-rank` over F_2: the 2x2 all-ones matrix has a certificate of length 1 (rank 1),
-- whereas `PR-rows` gives only length 2.
module Tensor.PartitionRankFactorExample where

open import Data.Fin.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Tensor.AnalyticBias isField using (R)
open import Tensor.PartitionRank R using (PR)
open import Tensor.PartitionRankFactor isField inverse nontrivial
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)

ones : Matrix 2 2
ones _ _ = i

rank-ones : Solve.rank ones ≡ 1
rank-ones = refl

certificate : PR 1 (asTensor ones)
certificate = PR-rank ones
