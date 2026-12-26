{-# OPTIONS --safe --without-K #-}
-- Sym^n term counts: C(n + m, m) ≤ (n + 1)^m on small instances.
-- Dimension 3 (m = 2), n = 3: C(5, 2) = 10 ≤ 4² = 16.
module Arithmetic.SymCountBoundExample where

open import Data.Nat.Base using (_≤_; _^_; s≤s; z≤n)
open import Probability.FixedWeight using (choose)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SymCountBound using (choose-poly; count-poly)

value : choose 5 2 ≡ 10
value = refl

bound : choose 5 2 ≤ 4 ^ 2
bound = choose-poly 2 3

-- Client form: any term count below the slot count C(5,2) is below 4².
client : 7 ≤ choose 5 2 → 7 ≤ 4 ^ 2
client = count-poly 2 3
