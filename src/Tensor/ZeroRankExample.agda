{-# OPTIONS --safe --without-K #-}
-- `zero-rank` over F_2: the 2x2 matrix [[1,1],[0,0]] has rank 1 and 2^(2-1) = 2 zeros.
module Tensor.ZeroRankExample where

open import Data.Nat.Base using (_^_; _∸_)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (isField; inverse; nontrivial)
open import Tensor.AnalyticBias isField using (Zero)
open import Tensor.AnalyticBiasExample using (rank1)
open import Tensor.ZeroRank isField inverse nontrivial
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)
open import Tensor.AnalyticBiasRestrict isField inverse nontrivial using (mat)

rank-of-rank1 : Solve.rank (mat rank1) ≡ 1
rank-of-rank1 = refl

zeros-from-rank : Zero rank1 ≡ 2 ^ (2 ∸ Solve.rank (mat rank1))
zeros-from-rank = zero-rank rank1
