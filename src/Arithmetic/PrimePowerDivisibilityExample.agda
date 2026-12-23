{-# OPTIONS --safe --without-K #-}
-- 12 ∣ 36 follows from the divisibility of 36 by the prime powers dividing 12 (here every p^e ∣ 12 divides 36).
module Arithmetic.PrimePowerDivisibilityExample where

open import Data.Nat.Base using (_^_; s≤s; z≤n)
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans)
open import Relation.Binary.PropositionalEquality using (refl)
open import Arithmetic.PrimePowerDivisibility

12∣36 : 12 ∣ 36
12∣36 = prime-powers⇒∣ 12 36 (s≤s z≤n) (λ p e pr d → ∣-trans d (divides 3 refl))
