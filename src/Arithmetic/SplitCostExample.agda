{-# OPTIONS --safe --without-K #-}
-- Segment d = 5 split as a = 2, b = 3, with unit costs L = 4,
-- L₊ = 6, L₋ = 1. Upper route: 2·4 + 3·6 = 26 = 5·4 + 3·(6 − 4).
-- Lower route: 2·1 + 3·4 = 14 = 5·4 + 2·(1 − 4); the shift is −6.
module Arithmetic.SplitCostExample where

open import Data.Integer.Base using (+_; -[1+_]; _+_; _-_; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SplitCost

upper-example : (+ 2) * (+ 4) + (+ 3) * (+ 6) ≡ + 26
upper-example = refl

upper-example-shift = upper-route-shift (+ 2) (+ 3) (+ 5) (+ 4) (+ 6) refl

lower-example-shift = lower-route-shift (+ 2) (+ 3) (+ 5) (+ 4) (+ 1) refl

lower-shift-value : (+ 2) * ((+ 1) - (+ 4)) ≡ -[1+ 5 ]
lower-shift-value = refl
