{-# OPTIONS --safe --without-K #-}
-- Weighted sum of Arithmetic.ProjectionCut.Interval.width-add over a finite list.
--
-- Each list item packages a width-add instance: two piece lengths, a hull
-- length, a seam length, and the proof piece⁺ + piece⁻ ≡ hull + seam that
-- `width-add` supplies for a projected cut. Attaching an integer weight wᵢ
-- to each item and summing over the list turns the pointwise identity into
--   Σᵢ wᵢ · (piece⁺ᵢ + piece⁻ᵢ) ≡ Σᵢ wᵢ · (hullᵢ + seamᵢ),
-- by distributing each weight over its instance of the identity and adding
-- the results. This module does not reprove width-add; it only combines
-- already-proved instances of it.
module Arithmetic.ProjectionCutSum where

open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Integer.Base using (ℤ; _+_; _-_; _*_; 0ℤ; _≤_; _⊔_; _⊓_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import Arithmetic.ProjectionCut using (module Interval)

-- One weighted instance of the width-add identity: the two piece lengths,
-- the hull length, the seam length, the weight, and the proof that the
-- pieces sum to the hull plus the seam (as produced by `width-add`).
record CutItem : Set where
  constructor cutItem
  field
    w piece⁺ piece⁻ hull seam : ℤ
    piece-eq : piece⁺ + piece⁻ ≡ hull + seam

open CutItem

-- The weighted sum of the two piece lengths over the list.
pieceSum : List CutItem → ℤ
pieceSum = foldr (λ it acc → w it * (piece⁺ it + piece⁻ it) + acc) 0ℤ

-- The weighted sum of the hull and seam lengths over the list.
hullSeamSum : List CutItem → ℤ
hullSeamSum = foldr (λ it acc → w it * (hull it + seam it) + acc) 0ℤ

-- The two weighted sums agree: distribute each weight over its item's
-- width-add identity, then add the results across the list.
weighted-cut-sum : ∀ xs → pieceSum xs ≡ hullSeamSum xs
weighted-cut-sum [] = refl
weighted-cut-sum (x ∷ xs) =
  cong₂ _+_ (cong (w x *_) (piece-eq x)) (weighted-cut-sum xs)

-- Build a weighted item from an actual pair of overlapping intervals
-- [a, b] and [c, d], using `Interval.width-add` for its piece-eq proof
-- instead of supplying piece⁺ + piece⁻ ≡ hull + seam directly.
fromInterval : ∀ (wt a b c d : ℤ) (a≤b : a ≤ b) (c≤d : c ≤ d)
               (meets : (a ⊔ c) ≤ (b ⊓ d)) → CutItem
fromInterval wt a b c d a≤b c≤d meets =
  cutItem wt (b - a) (d - c) (hull-hi - hull-lo) (meet-hi - meet-lo)
    (width-add (b - a) (d - c) (hull-hi - hull-lo) (meet-hi - meet-lo)
      refl refl refl refl)
  where open Interval a b c d a≤b c≤d meets
