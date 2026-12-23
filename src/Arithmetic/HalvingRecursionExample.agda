{-# OPTIONS --safe --without-K #-}
module Arithmetic.HalvingRecursionExample where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; ⌊_/2⌋; z≤n)
import Data.Nat.Properties as N
open import Data.Nat.Base using (_^_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.HalvingRecursion

_ : bitlength 8 ≡ 4
_ = refl

_ : bitlength 0 ≡ 0
_ = refl

-- A constant function satisfies T n ≤ 1 · T ⌊n/2⌋ with B = 5.
_ : ∀ n → 5 ≤ 1 ^ bitlength n * 5
_ = halving-bound (λ _ → 5) 1 5 N.≤-refl (λ _ → N.≤-reflexive refl)
