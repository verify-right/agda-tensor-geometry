{-# OPTIONS --safe --without-K #-}
-- Computed checks for Arithmetic.WindowPartition: both window endpoints, one point on each side of the
-- window, exact reconstruction on a list crossing all three ranges, and the degenerate empty window at
-- z = w = 0.
module Arithmetic.WindowPartitionExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (ℤ; +_) renaming (-_ to -ᶻ_; _+_ to _+ᶻ_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.WindowPartition
  using (bound; width; belowSum; middleSum; aboveSum; totalSum; reconstruct; middle-empty)

-- Weight f j = j, as an integer; z = 3, w = 2, so the window [−z−w, z) = [−5, 3) has width 2z+w = 8.
f : ℤ → ℤ
f j = j

z w : _
z = 3
w = 2

bound-check : bound z w ≡ -ᶻ (+ 5)
bound-check = refl

width-check : width z w ≡ 8
width-check = refl

-- j = −5 = bound z w: the lower endpoint lands in the middle, not below.
endpoint-low : belowSum f z w (-ᶻ (+ 5) ∷ []) ≡ + 0 × middleSum f z w (-ᶻ (+ 5) ∷ []) ≡ -ᶻ (+ 5)
endpoint-low = refl , refl

-- j = 2 = z − 1: the last point strictly below z lands in the middle.
endpoint-mid : middleSum f z w (+ 2 ∷ []) ≡ + 2
endpoint-mid = refl

-- j = 3 = z: lands above, not in the middle.
endpoint-high : middleSum f z w (+ 3 ∷ []) ≡ + 0 × aboveSum f z w (+ 3 ∷ []) ≡ + 3
endpoint-high = refl , refl

-- j = −6 < bound z w = −5: lands below.
endpoint-below : belowSum f z w (-ᶻ (+ 6) ∷ []) ≡ -ᶻ (+ 6)
endpoint-below = refl

-- Exact reconstruction on a list crossing all three ranges, including both endpoints.
sample : List ℤ
sample = -ᶻ (+ 6) ∷ -ᶻ (+ 5) ∷ + 2 ∷ + 3 ∷ []

reconstruct-check : totalSum f sample ≡ belowSum f z w sample +ᶻ middleSum f z w sample +ᶻ aboveSum f z w sample
reconstruct-check = reconstruct f z w sample

reconstruct-value : totalSum f sample ≡ -ᶻ (+ 6)
reconstruct-value = refl

-- Degenerate window z = w = 0: the middle sum vanishes for every list, e.g. one that straddles 0.
degenerate : middleSum f 0 0 (-ᶻ (+ 1) ∷ + 0 ∷ + 1 ∷ []) ≡ + 0
degenerate = middle-empty f (-ᶻ (+ 1) ∷ + 0 ∷ + 1 ∷ [])

degenerate-direct : middleSum f 0 0 (-ᶻ (+ 1) ∷ + 0 ∷ + 1 ∷ []) ≡ + 0
degenerate-direct = refl
