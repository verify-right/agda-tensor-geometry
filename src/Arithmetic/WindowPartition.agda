{-# OPTIONS --safe --without-K #-}
-- Splitting a weighted sum over signed exponents into a bounded middle window and two tails.
--
-- For a weight function f : ℤ → ℤ and nonnegative z, w : ℕ, the exponent axis splits into three
-- disjoint, exhaustive ranges around the window [−z−w, z):
--     below   j < −z−w
--     middle  −z−w ≤ j < z
--     above   j ≥ z
-- For a finite list js of exponents, `belowSum`, `middleSum`, `aboveSum` restrict Σ_{j ∈ js} f j to each
-- range. `reconstruct` proves the sum over all of js is their total (`totalSum`). `middle-bound-∈` bounds
-- the middle partial sum by (length js)·M from an entrywise bound M on f over the members of js — the
-- weakest assumption that gives a bound at all, since no relation between js and the window is required.
-- `middle-bound` specializes it to any js no longer than the window width z+(z+w) = 2z+w, giving the bound
-- (2z+w)·M; `middle-empty` records that the window is empty when z = w = 0, so the middle sum vanishes for
-- every list.
--
-- This is the finite list-sum shape of restricting a path-weight sum to a bounded "cheap" range of
-- exponents, as used (without being isolated as a lemma) when precision estimates in Arithmetic tensor
-- geometry §§5, 9, 16 split a sum over all exponents into a bounded window and two unbounded tails.
-- Source: Arithmetic tensor geometry (December 11, 2026), §9.2 "How substitution affects precision",
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
-- No theorem of the source is being named here: this module states and proves the generic three-way
-- partition-sum identity and its middle-window bound as standalone, reusable arithmetic.
--
-- Interpretation note on "middle bounds" (the README row gives no further detail): the length-based bound
-- `middle-bound-∈` and its window-width specialization `middle-bound` are the natural bounds obtainable
-- from an entrywise bound on f alone, without any assumption that js enumerates the window or is free of
-- repeats. This is stated as the intended reading, not asserted as the unique one.
module Arithmetic.WindowPartition where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; ∣_∣) renaming (_+_ to _+ᶻ_; -_ to -ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

open import Arithmetic.HeightCalculus using (Bound; bound-+)

------------------------------------------------------------------------
-- The window boundary and the three ranges

-- Lower edge of the middle window, written so that z = w = 0 reduces it to + 0 by computation.
bound : ℕ → ℕ → ℤ
bound z w = -ᶻ (+ (z + w))

-- Number of integers in the window [−z−w, z).
width : ℕ → ℕ → ℕ
width z w = z + (z + w)

totalSum : (ℤ → ℤ) → List ℤ → ℤ
totalSum f []       = + 0
totalSum f (j ∷ js) = f j +ᶻ totalSum f js

belowSum : (ℤ → ℤ) → ℕ → ℕ → List ℤ → ℤ
belowSum f z w []       = + 0
belowSum f z w (j ∷ js) with j ZP.<? bound z w
... | yes _ = f j +ᶻ belowSum f z w js
... | no  _ = belowSum f z w js

middleSum : (ℤ → ℤ) → ℕ → ℕ → List ℤ → ℤ
middleSum f z w []       = + 0
middleSum f z w (j ∷ js) with j ZP.<? bound z w
... | yes _ = middleSum f z w js
... | no  _ with j ZP.<? (+ z)
...   | yes _ = f j +ᶻ middleSum f z w js
...   | no  _ = middleSum f z w js

aboveSum : (ℤ → ℤ) → ℕ → ℕ → List ℤ → ℤ
aboveSum f z w []       = + 0
aboveSum f z w (j ∷ js) with j ZP.<? bound z w
... | yes _ = aboveSum f z w js
... | no  _ with j ZP.<? (+ z)
...   | yes _ = aboveSum f z w js
...   | no  _ = f j +ᶻ aboveSum f z w js

------------------------------------------------------------------------
-- Exact reconstruction: the three partial sums add up to the total.

private
  rearr-below : ∀ x b m a → x +ᶻ (b +ᶻ m +ᶻ a) ≡ (x +ᶻ b) +ᶻ m +ᶻ a
  rearr-below = solve-∀

  rearr-mid : ∀ x b m a → x +ᶻ (b +ᶻ m +ᶻ a) ≡ b +ᶻ (x +ᶻ m) +ᶻ a
  rearr-mid = solve-∀

  rearr-above : ∀ x b m a → x +ᶻ (b +ᶻ m +ᶻ a) ≡ b +ᶻ m +ᶻ (x +ᶻ a)
  rearr-above = solve-∀

reconstruct : ∀ f z w js → totalSum f js ≡ belowSum f z w js +ᶻ middleSum f z w js +ᶻ aboveSum f z w js
reconstruct f z w []       = refl
reconstruct f z w (j ∷ js) with j ZP.<? bound z w
... | yes _ = trans (cong (f j +ᶻ_) (reconstruct f z w js)) (rearr-below (f j) (belowSum f z w js) (middleSum f z w js) (aboveSum f z w js))
... | no  _ with j ZP.<? (+ z)
...   | yes _ = trans (cong (f j +ᶻ_) (reconstruct f z w js)) (rearr-mid (f j) (belowSum f z w js) (middleSum f z w js) (aboveSum f z w js))
...   | no  _ = trans (cong (f j +ᶻ_) (reconstruct f z w js)) (rearr-above (f j) (belowSum f z w js) (middleSum f z w js) (aboveSum f z w js))

------------------------------------------------------------------------
-- Middle-window bounds

-- An entrywise bound M on the members of js bounds the middle partial sum by (length js)·M. No
-- relation between js and the window is assumed: unaffected elements only ever weaken the bound.
middle-bound-∈ : ∀ f z w M js → (∀ {j} → j ∈ js → Bound M (f j)) → Bound (length js * M) (middleSum f z w js)
middle-bound-∈ f z w M []       h = z≤n
middle-bound-∈ f z w M (j ∷ js) h with j ZP.<? bound z w
... | yes _ = NP.≤-trans (middle-bound-∈ f z w M js (λ m → h (there m))) (NP.m≤n+m (length js * M) M)
... | no  _ with j ZP.<? (+ z)
...   | yes _ = bound-+ (f j) (middleSum f z w js) (h (here refl)) (middle-bound-∈ f z w M js (λ m → h (there m)))
...   | no  _ = NP.≤-trans (middle-bound-∈ f z w M js (λ m → h (there m))) (NP.m≤n+m (length js * M) M)

-- Specialized to any list no longer than the window width 2z+w: the middle sum is bounded by (2z+w)·M.
middle-bound : ∀ f z w M js → length js ≤ width z w → (∀ {j} → j ∈ js → Bound M (f j)) → Bound (width z w * M) (middleSum f z w js)
middle-bound f z w M js len h = NP.≤-trans (middle-bound-∈ f z w M js h) (NP.*-monoˡ-≤ M len)

-- Degenerate window: when z = w = 0 the window [−0−0, 0) is empty, so no element of any list can land
-- in the middle range and the middle partial sum vanishes identically.
middle-empty : ∀ f js → middleSum f 0 0 js ≡ + 0
middle-empty f []       = refl
middle-empty f (j ∷ js) with j ZP.<? bound 0 0
... | yes _ = middle-empty f js
... | no ¬p with j ZP.<? (+ 0)
...   | yes p = ⊥-elim (¬p p)
...   | no  _ = middle-empty f js
