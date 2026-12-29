{-# OPTIONS --safe --without-K #-}
-- One class pinned at price 0 on the product Strassen preorder ℕ × ℕ.
--
-- Algebra.AsymptoticPriceNonneg gives a lower bound 0ℚ for every class of the
-- asymptotic cost at base (2 , 1), in particular for the multiplicative unit and
-- for (1 , 0).  CostPinTower.base of the unit bound is a tower with no required
-- classes.  pin-several-from on that tower, with the single class (1 , 0) at
-- lower bound 0ℚ and upper cost price-1,0 and with an empty tail, pins (1 , 0)
-- at 0ℚ.
module Algebra.CostPinSeveralRegression where

open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
open import Algebra.StrassenPreorderProduct using (ℕ²; isStrassenPreorder)
open import Algebra.StrassenPreorderProductRegression using (κ; price; price-1,0)
open import Algebra.AsymptoticPriceNonneg ℕ² isStrassenPreorder κ using (price-nonneg)
open import Algebra.CostSaturation using (module Saturation)
open import Data.List.Base using ([])
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (0ℚ)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open CommutativeSemiring ℕ² renaming (*-commutativeMonoid to M) using ()
open CommutativeMonoid M using (Carrier; ε)
open import Algebra.CostSatLift M price using (lb-lift)

-- A lower bound 0ℚ for every class, including the unit and (1 , 0).
-- The rational is explicit: unification does not recover it from the cost predicate.
lb-0 : ∀ (x : Carrier) → Saturation.LowerBound M price x 0ℚ
lb-0 x = lb-lift {z = x} {s = 0ℚ} (λ u h → price-nonneg {x = x} {u = u} h)

lb-unit : Saturation.LowerBound M price ε 0ℚ
lb-unit = lb-0 ε

lb-1,0 : Saturation.LowerBound M price (1 , 0) 0ℚ
lb-1,0 = lb-0 (1 , 0)

import Algebra.CostPinTower
import Algebra.CostPinSeveral

module T = Algebra.CostPinTower M price
module S = Algebra.CostPinSeveral M price

-- The unit bound is the base tower.
tower : T.Tower price [] []
tower = T.base lb-unit

-- One distinguished class: (1 , 0), lower bound 0ℚ, upper cost price-1,0.
d10 : S.Dist price
d10 = S.dist (1 , 0) 0ℚ 0ℚ lb-1,0 price-1,0

several = S.pin-several-from tower d10 S.[]

-- (1 , 0) is pinned at 0ℚ.
pinned-1,0 : Saturation.LowerBound M (S.Several.rel several) (1 , 0) 0ℚ
           × Saturation.Pinned M (S.Several.rel several) (1 , 0)
pinned-1,0 = S.pinned-lower-from tower d10 S.[] (here refl)
