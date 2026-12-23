{-# OPTIONS --safe --without-K #-}
-- p = 2, h = 7: instance of the budget, and the digit identity for 7 = 111₂.
module Arithmetic.NodeDenominatorBoundExample where

open import Data.Nat.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.NodeDenominatorBound 0

-- v₂(7!) = 4, v₂(3!) = 1, v₂(4!) = 3.
v7 : L 7 7 ≡ 4
v7 = refl

-- (2−1)·(7 + 1 + 3) = 11 ≤ 14.
budget-l3 : suc 0 * (7 + (L 7 3 + L 7 (7 ∸ 3))) ≤ 2 * 7
budget-l3 = node-budget 7 7 3 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))) (s≤s (s≤s (s≤s z≤n)))

digits-7 : suc 0 * L 7 7 + S 7 7 ≡ 7
digits-7 = legendre-digits 7 7 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
