{-# OPTIONS --safe --without-K #-}
-- Restricting to r active slots of MapCoefficient.expand, selected by an
-- injection.
--
-- expand h As returns a family G of slots (length ds) h maps with
--   sum (λ i → act (G i) T x) ≈ coeff (F.act As (lift T) x) h.
-- Given an injection e : Fin r → Fin (slots (length ds) h) such that every
-- slot outside its image acts by zero on T, Arithmetic.ActiveSlotSum's
-- active-slot-sum reduces the full sum to the r selected summands, so the
-- degree-h coefficient is their sum alone. Arithmetic.BinomialGrouping's
-- indexed-copy-restricts turns that r-summand family into a restriction
-- witness from ⟨ r ⟩⊗ T.
--
-- Boundary at r = 0. indexed-copy-restricts is stated for every m,
-- including 0 (its shape witness L only fixes the legs, which m = 0
-- supplies no copy to use); so is active-slot-sum, whose r = 0 case is the
-- empty selection, proved by Arithmetic.ActiveSlotSum directly (no
-- postulate). At r = 0 the hypothesis forces every slot to act by zero on
-- T, the coefficient is 0#, and the result is
-- Restricts (⟨ 0 ⟩⊗ T) (λ x → 0#), i.e. the empty tensor restricts the
-- zero function.
--
-- This generalizes Arithmetic.SingleSlotRestriction (the case r = 1, e the
-- constant function at one slot) to r active slots, by the same
-- active-slot-sum/indexed-copy-restricts route MapCoefficient.extract uses
-- for the case e = id (r = slots (length ds) h, no slot excluded). Not a
-- port of a formal source; a composition of the two generalizations above.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.ActiveSlotRestriction {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R
import Tensor.Finite P as F
open import Tensor.Extraction R P L using (slots)
open import Tensor.Restriction R using (Restricts; restricts-congʳ)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_)
open import Arithmetic.BinomialGrouping R using (indexed-copy-restricts)
open import Arithmetic.ActiveSlotSum R using (active-slot-sum)
open import Arithmetic.MapCoefficient R P L using (expand; constants)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; length)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open Tensor.Coefficients.Laws L using (C; coeff)

private
  lift : ∀ {ds} → Tensor ds → F.Tensor ds
  lift T i = C (T i)

-- Every slot outside the image of e acts by zero on T, for every output
-- index x.
ZeroOutside : ∀ {d ds es r} h (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) →
  (Fin r → Fin (slots (length ds) h)) → Set ℓ
ZeroOutside h As T e =
  ∀ j → (∀ i → j ≢ e i) → ∀ x → act (proj₁ (expand h As) j) T x ≈ 0#

-- The degree-h coefficient as a restriction of the r active copies ⟨ r ⟩⊗ T.
active-slot-restriction : ∀ {d ds es r} h (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds))
  (e : Fin r → Fin (slots (length ds) h)) → (∀ {i j} → e i ≡ e j → i ≡ j) →
  ZeroOutside h As T e →
  Restricts (⟨ r ⟩⊗ T) (λ x → coeff (F.act As (lift T) x) h)
active-slot-restriction h As T e einj zero-outside =
  restricts-congʳ
    (λ x → trans (sym (active-slot-sum e einj (f x) (zfun x))) (proj₂ (expand h As) T x))
    (indexed-copy-restricts (constants As) (λ i → proj₁ (expand h As) (e i)) T)
  where
  f : ∀ x j → Carrier
  f x j = act (proj₁ (expand h As) j) T x

  zfun : ∀ x j → (∀ i → j ≢ e i) → f x j ≈ 0#
  zfun x j hyp = zero-outside j hyp x
