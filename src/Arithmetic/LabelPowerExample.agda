{-# OPTIONS --safe --without-K #-}
module Arithmetic.LabelPowerExample where

open import Data.Nat.Base using (ℕ; _≤_; _+_; _*_; s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.LabelPower using (B; closed; lift)

-- s = 0: the only word is empty, so B is zero and the successor is 1.
empty-word : B 0 7 ≡ 0
empty-word = refl

empty-closed : 1 + B 0 7 ≡ 1
empty-closed = closed 0 7

-- (3 + 1)^2 ∸ 1 = 15.
square : B 2 3 ≡ 15
square = refl

square-closed : 1 + B 2 3 ≡ 16
square-closed = closed 2 3

-- 1 + 2 ≤ (1 + 1)(1 + 2), and the length-2 label counts obey the same bound.
base : 1 + 2 ≤ (1 + 1) * (1 + 2)
base = s≤s (s≤s (s≤s z≤n))

lifted : 1 + B 2 2 ≤ (1 + B 2 1) * (1 + B 2 2)
lifted = lift 2 2 1 2 base

-- 1 + 4 ≤ (1 + 1)(1 + 2). The unit length still lifts: both sides are 1.
unit-base : 1 + 4 ≤ (1 + 1) * (1 + 2)
unit-base = s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))

unit-lifted : 1 + B 0 4 ≤ (1 + B 0 1) * (1 + B 0 2)
unit-lifted = lift 0 4 1 2 unit-base
