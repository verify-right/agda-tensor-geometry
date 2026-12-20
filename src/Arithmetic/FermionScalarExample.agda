{-# OPTIONS --safe --without-K #-}
-- Both sides of `differentiated-kernel` at sample modes, checked by computation.
module Arithmetic.FermionScalarExample where

open import Data.Nat.Base using (_∸_)
open import Data.Integer.Base using (+_; -[1+_]; _-_; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (choose)
open import Probability.FactorialInversion using (alt)
open import Arithmetic.FermionKernel using (F)

-- (r, i, j) = (3, 1, 2): -C(4, 1)·C(3, 2) = -C(3, 1)·F 4 1 = -12.
left-3-1-2 : alt 1 * + choose 4 1 * + choose 3 2 ≡ -[1+ 11 ]
left-3-1-2 = refl

right-3-1-2 : alt 1 * + choose 3 1 * F 4 (+ 3 - + 2) ≡ -[1+ 11 ]
right-3-1-2 = refl

-- (r, i, j) = (1, 1, 2): C(1, 2) = 0 and F 4 (-1) = 0.
left-1-1-2 : alt 1 * + choose 2 1 * + choose 1 2 ≡ + 0
left-1-1-2 = refl

right-1-1-2 : alt 1 * + choose 3 1 * F 4 (+ 1 - + 2) ≡ + 0
right-1-1-2 = refl

-- Truncated subtraction 1 ∸ 2 = 0 would give -3 instead.
truncated-1-1-2 : alt 1 * + choose 3 1 * F 4 (+ (1 ∸ 2)) ≡ -[1+ 2 ]
truncated-1-1-2 = refl
