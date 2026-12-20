{-# OPTIONS --safe --without-K #-}
-- A worked instance of `Arithmetic.CutCounts.open-bound⁺` showing the
-- bound is tight: five sites, one on the minus side, two on the
-- cutting line, one on the plus side, and one extra plus site outside
-- Z. Widening the plus-side part of Z by the two zero sites (the
-- selected extremes) gives exactly |Z| - 1 sites, the worst case the
-- lemma allows.
module Arithmetic.CutCountsExample where

open import Data.Nat.Base using (ℕ; suc; _≤_; z≤n; s≤s)
open import Data.Vec.Base using (_∷_; [])
open import Data.Fin.Subset using (Subset; inside; outside; ∣_∣; _∪_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Arithmetic.CutCounts
  using (open⁺OfZ; open⁻OfZ; zeroOfZ; open-bound⁺)

-- Site 0 is strictly minus, sites 1 and 2 are on the cutting line,
-- site 3 is strictly plus; site 4 is also strictly plus but not in Z.
ss : _
ss = ⊖ ∷ 0s ∷ 0s ∷ ⊕ ∷ ⊕ ∷ []

Z : Subset 5
Z = inside ∷ inside ∷ inside ∷ inside ∷ outside ∷ []

-- The two selected extremes: the two sites of Z on the cutting line.
E : Subset 5
E = outside ∷ inside ∷ inside ∷ outside ∷ outside ∷ []

_ : ∣ open⁺OfZ ss Z ∣ ≡ 1
_ = refl

_ : ∣ open⁻OfZ ss Z ∣ ≡ 1
_ = refl

_ : ∣ zeroOfZ ss Z ∣ ≡ 2
_ = refl

_ : ∣ Z ∣ ≡ 4
_ = refl

-- The bound is sharp here: suc (plus side ∪ extremes) = 4 = |Z|.
bound : suc ∣ open⁺OfZ ss Z ∪ E ∣ ≤ ∣ Z ∣
bound = open-bound⁺ ss Z E refl refl (s≤s (s≤s z≤n)) (s≤s z≤n)
