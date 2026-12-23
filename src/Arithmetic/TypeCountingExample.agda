{-# OPTIONS --safe --without-K #-}
-- m = 4, parts (2,1,1): 12 · (2² · 1 · 1) = 48 ≤ 4⁴ = 256.
module Arithmetic.TypeCountingExample where

open import Data.Nat.Base
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.Multinomial
open import Arithmetic.TypeCounting

lhs : multinomial (2 ∷ 1 ∷ 1 ∷ []) * product-powers (2 ∷ 1 ∷ 1 ∷ []) ≡ 48
lhs = refl

bound : multinomial (2 ∷ 1 ∷ 1 ∷ []) * product-powers (2 ∷ 1 ∷ 1 ∷ []) ≤ 4 ^ 4
bound = type-count-bound (2 ∷ 1 ∷ 1 ∷ [])
