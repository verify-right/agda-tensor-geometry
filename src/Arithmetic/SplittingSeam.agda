{-# OPTIONS --safe --without-K #-}
-- The seam extremes of a splitting line (Eto, Lemma A.9).
--
-- A `SplitWitness` fixes a line through sites i ≠ j of Z. Its seam is
-- Z ∩ line = {k ∈ Z | orient (P i) (P j) (P k) = 0}, a nonempty set since
-- it contains i. The functional k ↦ ⟨P j − P i, P k⟩ orders the seam along
-- the line; `seam` returns the mask E = {lo, hi} of its minimiser and
-- maximiser, so that `chooseCut seam` is a complete cut chooser.
--
--   seam-⊆       E ⊆ Z ∩ line (hence E ⊆ the seam K = (Z ∩ line) ∪ C).
--   seam-bounds  every k ∈ Z ∩ line has ⟨d, P lo⟩ ≤ ⟨d, P k⟩ ≤ ⟨d, P hi⟩.
--
-- C = ∅ is assumed: the extremes of (Z ∩ line) ∪ C for a nonempty set C of
-- added crossing sites need the same construction on that larger seam
-- (`SeamExtremes.extremes`).
module Arithmetic.SplittingSeam where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.CutTree using ()
open import Arithmetic.CutTreeMeasure using (online)
open import Arithmetic.EuclidLength using (dot)
open import Arithmetic.Orientation
open import Arithmetic.SeamExtremes
open import Arithmetic.SplittingChooser
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _⊆_; ∣_∣; Nonempty)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_≤_ to _≤ℚ_)
open import Data.Vec.Base using (Vec)

module _ {n : ℕ} (pts : Vec Point n) where

  -- The functional along the line through i and j.
  along : Fin n → Fin n → Fin n → ℚ
  along i j k = dot (diff (P pts j) (P pts i)) (P pts k)

  -- Extremes of the seam of the witness.
  record Seam {Z : Subset n} (w : SplitWitness pts Z) : Set where
    constructor seamOf
    i = proj₁ w
    j = proj₁ (proj₂ w)
    field
      lo hi : Fin n
      lo∈ : lo ∈ online (seamSigns pts i j) Z
      hi∈ : hi ∈ online (seamSigns pts i j) Z
      bounds : ∀ {k} → k ∈ online (seamSigns pts i j) Z →
        along i j lo ≤ℚ along i j k × along i j k ≤ℚ along i j hi

  private
    mk : ∀ {Z : Subset n} (w : SplitWitness pts Z) →
      (Σ (Fin n) λ lo → Σ (Fin n) λ hi → lo ∈ online (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z ×
        hi ∈ online (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z ×
        (∀ {k} → k ∈ online (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z →
          along (proj₁ w) (proj₁ (proj₂ w)) lo ≤ℚ along (proj₁ w) (proj₁ (proj₂ w)) k ×
          along (proj₁ w) (proj₁ (proj₂ w)) k ≤ℚ along (proj₁ w) (proj₁ (proj₂ w)) hi)) → Seam w
    mk w (lo , hi , lo∈ , hi∈ , bnd) = seamOf lo hi lo∈ hi∈ bnd

    seam-nonempty : ∀ {Z : Subset n} (w : SplitWitness pts Z) →
      Nonempty (online (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z)
    seam-nonempty (i , j , _ , _ , (i∈ , _) , _) =
      i , ⇒online pts i j _ i i∈ (orient-same₂ (P pts i) (P pts j))

  -- abstract: clients never unfold the search over the seam.
  abstract
    seam-extremes : ∀ {Z} (w : SplitWitness pts Z) → Seam w
    seam-extremes w = mk w (extremes (along (proj₁ w) (proj₁ (proj₂ w))) _ (seam-nonempty w))

  -- The mask E of the extremes.
  seamMask : ∀ {Z} (w : SplitWitness pts Z) → Subset n
  seamMask w = extremeMask (Seam.lo (seam-extremes w)) (Seam.hi (seam-extremes w))

  seamMask≤2 : ∀ {Z} (w : SplitWitness pts Z) → ∣ seamMask w ∣ ≤ 2
  seamMask≤2 w = extremeMask≤2 (Seam.lo (seam-extremes w)) (Seam.hi (seam-extremes w))

  seam : ∀ Z → SplitWitness pts Z → Σ (Subset n) λ E → ∣ E ∣ ≤ 2
  seam Z w = seamMask w , seamMask≤2 w

  seam-⊆ : ∀ {Z} (w : SplitWitness pts Z) → seamMask w ⊆ online (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z
  seam-⊆ w = extremeMask-⊆ (Seam.lo∈ (seam-extremes w)) (Seam.hi∈ (seam-extremes w))

  -- The complete chooser of cuts.
  chooseSeamCut : ∀ Z → _
  chooseSeamCut = chooseCut pts seam
