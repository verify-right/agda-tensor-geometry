{-# OPTIONS --safe --without-K #-}
-- Restricting to a single slot of MapCoefficient.expand.
--
-- expand h As returns a family of maps G, one per slot, with
--   sum (λ i → act (G i) T x) ≈ coeff (F.act As (lift T) x) h.
-- If every slot other than a chosen t acts by zero on T, the sum collapses
-- to the single summand at t (Arithmetic.SelectionScatter.sum-single), so
-- the map at t alone restricts T to the extracted coefficient tensor.
-- The family G need not come from a unique degree profile: this module
-- only assumes the stated zero-elsewhere hypothesis, not uniqueness.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.SingleSlotRestriction {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R
import Tensor.Finite P as F
open import Tensor.Extraction R P L using (slots)
open import Tensor.Restriction R using (Restricts; restricts)
open import Arithmetic.SelectionScatter R using (sum-single)
open import Arithmetic.MapCoefficient R P L using (expand)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; length)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≢_)

-- Zero-elsewhere hypothesis: every slot other than t acts by zero on T,
-- for every output index x.
ZeroElsewhere : ∀ {d ds es} h (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) →
  Fin (slots (length ds) h) → Set ℓ
ZeroElsewhere h As T t =
  ∀ s → s ≢ t → ∀ x → act (proj₁ (expand h As) s) T x ≈ 0#

single-slot : ∀ {d ds es} h (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds))
  (t : Fin (slots (length ds) h)) → ZeroElsewhere h As T t →
  Restricts T _
single-slot h As T t zero-elsewhere = restricts (proj₁ (expand h As) t) (λ x →
  trans (sym (sum-single t (λ i → act (proj₁ (expand h As) i) T x)
                (λ s ne → zero-elsewhere s ne x)))
        (proj₂ (expand h As) T x))
