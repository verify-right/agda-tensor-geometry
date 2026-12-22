{-# OPTIONS --safe --without-K #-}
-- The cut tree of Eto's Lemma A.9, built by recursion on |Z|.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9 and Lemma A.7(a):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- A node of the tree for Z is a cut of Z along a line (`Cut Z`) whose two
-- children are trees for the hull-reduced sets Y⁺, Y⁻ of
-- Arithmetic.CutTreeMeasure, not for the closed sides Z±. The children
-- are smaller than Z by `Y⁺-smaller` and `Y⁻-smaller`, so `build` is
-- well-founded recursion on |Z| (Data.Nat.Induction).
--
-- The choice of the line (Lemma A.7(a)) and of the seam extremes is the
-- input `choose : ∀ Z → Maybe (Cut Z)`; `nothing` ends the branch in a
-- leaf. `Cut Z` contains only the combinatorial content of the choice:
-- the signs of the sites, the mask E of at most two seam extremes, and the
-- counts that make the recursion terminate.
--

open import Data.Nat.Base using (ℕ)
module Arithmetic.CutTree {n : ℕ} where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.CutMasks using (Sign)
open import Arithmetic.CutTreeMeasure
open import Data.Fin.Subset using (Subset; ∣_∣)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (_≤_; _<_)
open import Data.Nat.Induction using (<-rec)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Data.Unit.Base using (⊤; tt)

private
  Mask = Subset n

-- One cut of Z: signs, the seam extremes E and the counts of Lemma A.9.
record Cut (Z : Mask) : Set where
  field
    ss : Vec Sign n
    E : Mask
    E≤2 : ∣ E ∣ ≤ 2
    line≥2 : 2 ≤ ∣ online ss Z ∣
    side⁺≥1 : 1 ≤ ∣ open⁺ ss Z ∣
    side⁻≥1 : 1 ≤ ∣ open⁻ ss Z ∣

module _ {Z : Mask} (c : Cut Z) where
  open Cut c
  Y⁺ᶜ Y⁻ᶜ : Mask
  Y⁺ᶜ = Y⁺ ss Z E
  Y⁻ᶜ = Y⁻ ss Z E

  child⁺< : ∣ Y⁺ᶜ ∣ < ∣ Z ∣
  child⁺< = Y⁺-smaller ss Z E E≤2 line≥2 side⁻≥1

  child⁻< : ∣ Y⁻ᶜ ∣ < ∣ Z ∣
  child⁻< = Y⁻-smaller ss Z E E≤2 line≥2 side⁺≥1

-- Trees for Z: a leaf, or a cut with trees for the two reduced sides.
data CutTree : Mask → Set where
  leaf : ∀ Z → CutTree Z
  node : ∀ {Z} (c : Cut Z) → CutTree (Y⁺ᶜ c) → CutTree (Y⁻ᶜ c) → CutTree Z

-- A.9: recursion on |Z|, carrying a property Q of the subtrees. The size
-- is the index of the recursion. `Q` is how a client proves validity of the
-- tree it builds, since the unfolding equation of `<-rec` is not available.
buildWith : (choose : ∀ Z → Maybe (Cut Z))
  (Q : ∀ {Z} → CutTree Z → Set)
  (qleaf : ∀ Z → choose Z ≡ nothing → Q (leaf Z))
  (qnode : ∀ Z (c : Cut Z) → choose Z ≡ just c →
           ∀ {l r} → Q l → Q r → Q (node c l r)) →
  ∀ Z → Σ (CutTree Z) Q
buildWith choose Q qleaf qnode Z =
  <-rec (λ m → ∀ Z → ∣ Z ∣ ≡ m → Σ (CutTree Z) Q) step ∣ Z ∣ Z refl
  where
  step : ∀ m → (∀ {k} → k < m → ∀ Z → ∣ Z ∣ ≡ k → Σ (CutTree Z) Q) →
    ∀ Z → ∣ Z ∣ ≡ m → Σ (CutTree Z) Q
  step m rec Z refl with choose Z in eq
  ... | nothing = leaf Z , qleaf Z eq
  ... | just c with rec (child⁺< c) _ refl | rec (child⁻< c) _ refl
  ...   | l , ql | r , qr = node c l r , qnode Z c eq ql qr

-- The tree without a property.
build : (choose : ∀ Z → Maybe (Cut Z)) → ∀ Z → CutTree Z
build choose Z = proj₁ (buildWith choose (λ _ → ⊤) (λ _ _ → tt) (λ _ _ _ _ _ → tt) Z)
