{-# OPTIONS --safe --without-K #-}
-- Max of four corners and the base cost removal, evaluated on numbers.
module Arithmetic.SplitMidpointCostExample where

open import Data.Integer.Base using (+_; -[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SplitMidpointCost using (max4)

-- Corner costs 7, 9, 4, 8 with base cost D = 6 and penalty κ = 1:
-- the left side of `split-midpoint-cost` is 9 + 1 − 6 = 4.
max-corners : max4 (+ 7) (+ 9) (+ 4) (+ 8) ≡ + 9
max-corners = refl

max-negative : max4 -[1+ 2 ] -[1+ 0 ] -[1+ 4 ] -[1+ 1 ] ≡ -[1+ 0 ]
max-negative = refl
