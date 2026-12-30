{-# OPTIONS --safe --without-K #-}
-- One saturation pin for (3 , 1) on ℕ × ℕ, base κ = (2 , 1).
--
-- The lower bound is 3/2, from 2³ ≤ 3², and the exhibited upper price is 2.
-- The tail of `pin-several-from` is the empty list of the relation after this pin,
-- so its type is the extended relation, not the original one. The pin lives in that
-- extension. It does not cancel a catalyst in the original asymptotic cost.
module Algebra.PinSecondRegression where

open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
open import Algebra.CostPinSecond using (price; 2ℚ; ratio; lb-3/2; price-2; not-lb-2)
open import Algebra.CostSaturation using (module Saturation)
open import Algebra.StrassenPreorderProduct using (ℕ²; isStrassenPreorder)
open import Data.List.Base using ([])
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (0ℚ)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open CommutativeSemiring ℕ² renaming (*-commutativeMonoid to MM) using ()
open CommutativeMonoid MM using (Carrier; ε)
open import Algebra.AsymptoticPriceNonneg ℕ² isStrassenPreorder (2 , 1) using (price-nonneg)
open import Algebra.CostSatLift MM price using (lb-lift)

lb-unit : Saturation.LowerBound MM price ε 0ℚ
lb-unit = lb-lift {z = ε} {s = 0ℚ} (λ u h → price-nonneg {x = ε} {u = u} h)

import Algebra.CostPinTower
import Algebra.CostPinSeveral

module T = Algebra.CostPinTower MM price
module S = Algebra.CostPinSeveral MM price

tower : T.Tower price [] []
tower = T.base lb-unit

-- Distinguished class (3 , 1), lower bound 3/2, upper cost 2. Tail empty.
d31 : S.Dist price
d31 = S.dist (3 , 1) (ratio 3 1) 2ℚ (lb-3/2 1) price-2

several = S.pin-several-from tower d31 S.[]

pinned-3/2 : Saturation.LowerBound MM (S.Several.rel several) (3 , 1) (ratio 3 1)
           × Saturation.Pinned MM (S.Several.rel several) (3 , 1)
pinned-3/2 = S.pinned-lower-from tower d31 S.[] (here refl)

-- 2 is an upper price, not a lower bound.
upper-not-lower = not-lb-2
