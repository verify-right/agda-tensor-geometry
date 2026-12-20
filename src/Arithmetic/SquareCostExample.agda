{-# OPTIONS --safe --without-K #-}
-- Computed instance of `Arithmetic.SquareCost.square-cost-cleared`.
--
-- Take q = 2, m = 1, C = 1. Then 4*q^m − 3 = 5, and the hypothesis
-- q^(8*m) ≤ C^m*(4*q^m−3)^4 reads 256 ≤ 625, which holds. The
-- conclusion q^(4*m) ≤ 4^4*C^m reads 16 ≤ 256.
module Arithmetic.SquareCostExample where

open import Data.Nat.Base using (_≤_; _*_; _^_; _∸_; s≤s; z≤n)
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (toWitness)
open import Arithmetic.SquareCost

1≤2 : 1 ≤ 2
1≤2 = s≤s z≤n

hyp : 2 ^ (8 * 1) ≤ 1 ^ 1 * (4 * 2 ^ 1 ∸ 3) ^ 4
hyp = toWitness {a? = 2 ^ (8 * 1) ≤? 1 ^ 1 * (4 * 2 ^ 1 ∸ 3) ^ 4} _

conclusion : 2 ^ (4 * 1) ≤ 4 ^ 4 * 1 ^ 1
conclusion = square-cost-cleared 2 1 1 1≤2 hyp
