{-# OPTIONS --safe --without-K #-}
-- Lengths of the overlapping intervals [0, 2] and [1, 4]: 2 + 3 = 4 + 1.
module Arithmetic.ProjectionCutExample where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _≤_; _⊔_; _⊓_; +≤+)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.ProjectionCut

a≤b : (+ 0) ≤ (+ 2)
a≤b = +≤+ z≤n

c≤d : (+ 1) ≤ (+ 4)
c≤d = +≤+ (s≤s z≤n)

meets : ((+ 0) ⊔ (+ 1)) ≤ ((+ 2) ⊓ (+ 4))
meets = +≤+ (s≤s z≤n)

open Interval (+ 0) (+ 2) (+ 1) (+ 4) a≤b c≤d meets

-- Both sides compute to + 5.
lengths : ((+ 2) - (+ 0)) + ((+ 4) - (+ 1)) ≡ + 5
lengths = refl

identity : ((+ 2) - (+ 0)) + ((+ 4) - (+ 1))
         ≡ (hull-hi - hull-lo) + (meet-hi - meet-lo)
identity = length-add

-- The pieces, the hull and the seam are these four lengths.
widths : (+ 2) + (+ 3) ≡ (+ 4) + (+ 1)
widths = width-add (+ 2) (+ 3) (+ 4) (+ 1) refl refl refl refl
