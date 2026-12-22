{-# OPTIONS --safe --without-K #-}
-- Two weighted cut items: a touching pair of intervals, whose seam has
-- length 0, carried with weight 3; and an overlapping pair carried with
-- weight 0, which contributes 0 · (piece⁺ + piece⁻) = 0 · (hull + seam)
-- to both sums regardless of its lengths.
module Arithmetic.ProjectionCutSumExample where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Integer.Base using (ℤ; +_; _+_; _≤_; _⊔_; _⊓_; +≤+)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.ProjectionCutSum

-- Touching intervals [0, 2] and [2, 5]: they meet only at the point 2, so
-- the overlap (the seam) has length 0.
touch-a≤b : (+ 0) ≤ (+ 2)
touch-a≤b = +≤+ z≤n

touch-c≤d : (+ 2) ≤ (+ 5)
touch-c≤d = +≤+ (s≤s (s≤s z≤n))

touch-meets : ((+ 0) ⊔ (+ 2)) ≤ ((+ 2) ⊓ (+ 5))
touch-meets = +≤+ (s≤s (s≤s z≤n))

touching : CutItem
touching = fromInterval (+ 3) (+ 0) (+ 2) (+ 2) (+ 5)
              touch-a≤b touch-c≤d touch-meets

-- Overlapping intervals [0, 2] and [1, 4], carried with weight 0.
zero-a≤b : (+ 0) ≤ (+ 2)
zero-a≤b = +≤+ z≤n

zero-c≤d : (+ 1) ≤ (+ 4)
zero-c≤d = +≤+ (s≤s z≤n)

zero-meets : ((+ 0) ⊔ (+ 1)) ≤ ((+ 2) ⊓ (+ 4))
zero-meets = +≤+ (s≤s z≤n)

zero-weighted : CutItem
zero-weighted = fromInterval (+ 0) (+ 0) (+ 2) (+ 1) (+ 4)
                  zero-a≤b zero-c≤d zero-meets

items : List CutItem
items = touching ∷ zero-weighted ∷ []

-- The touching pair contributes 3 · (2 + 3) = 15 on the piece side, and
-- 3 · (5 + 0) = 15 on the hull-seam side: the seam has length 0.
-- The zero-weighted pair contributes 0 to both sides.
pieceSumComputed : pieceSum items ≡ + 15
pieceSumComputed = refl

hullSeamSumComputed : hullSeamSum items ≡ + 15
hullSeamSumComputed = refl

weighted-example : pieceSum items ≡ hullSeamSum items
weighted-example = weighted-cut-sum items
