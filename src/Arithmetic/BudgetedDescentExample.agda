{-# OPTIONS --safe --without-K #-}
module Arithmetic.BudgetedDescentExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.BudgetedDescent

-- Counting down by one at unit cost: a run from n costs at most 1 · n.
data Down : ℕ → ℕ → Set where
  dec : ∀ n → Down (suc n) n

dec< : ∀ {s t} → Down s t → t < s
dec< (dec n) = N.≤-refl

open Descent Down (λ _ → 1) (λ n → n) 1 dec< (λ _ → s≤s z≤n)

run3 : Run 3 0 _
run3 = dec 2 ▷ dec 1 ▷ dec 0 ▷ stop

_ : _
_ = budget run3
