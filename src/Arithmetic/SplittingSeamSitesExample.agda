{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.SplittingSeamSites (types only): the extremes of
-- (Z ∩ line) ∪ C lie in that set, there are at most two of them, and every
-- site of the set lies on the segment between them.
module Arithmetic.SplittingSeamSitesExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.Segment using (Seg)
open import Arithmetic.SplittingChooser using (SplitWitness; P)
open import Arithmetic.SplittingSeamSites
open import Data.Fin.Subset using (Subset; _∈_; _⊆_; ∣_∣)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base using (0ℚ)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_)

module _ {n : ℕ} (pts : Vec Point n) (C : Subset n) {Z : Subset n} (w : SplitWitness pts Z) where
  mask-⊆ : seamMaskC pts C w ⊆ seamSet pts C w
  mask-⊆ = seamMaskC-⊆ pts C w

  mask-size : ∣ seamMaskC pts C w ∣ ≤ 2
  mask-size = seamMaskC≤2 pts C w

  between : (∀ {k} → k ∈ C → orient (P pts (proj₁ w)) (P pts (proj₁ (proj₂ w))) (P pts k) ≡ 0ℚ) →
    ∀ {k} → k ∈ seamSet pts C w → Seg (P pts (SeamC.lo (seamC pts C w))) (P pts (SeamC.hi (seamC pts C w))) (P pts k)
  between = seamC-seg pts C w
