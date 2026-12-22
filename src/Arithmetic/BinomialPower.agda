{-# OPTIONS --safe --without-K #-}
-- Arithmetic.SlotCount.slots≡choose identifies the slot count of
-- Arithmetic.MapDegeneration.Powers.restrict-with with the binomial
-- coefficient C(k·h + m, m), m the number of non-leading legs. Reading
-- the identity as an inequality gives the binomial budget directly,
-- sharper than the overhead bound used by Powers.restrict.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.BinomialPower {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
private module S = CommutativeSemiring P
open Tensor.Coefficients.Laws L
open Tensor.Coefficients.Leading R P L using (Lead)
open import Tensor.Finite R using (Tensor)
import Tensor.Finite P as F
open import Tensor.Legwise using (module Ops)
open Ops R using (power)
open import Tensor.Restriction R using (Restricts)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_)
open import Arithmetic.MapDegeneration R P L using (module Powers)
open import Arithmetic.SlotCount R P L using (slots≡choose)
open import Probability.FixedWeight using (choose)
open import Data.Nat.Base using (ℕ; _≤_) renaming (_*_ to _*ₙ_; _+_ to _+ₙ_)
open import Data.Nat.Properties using (≤-reflexive)
open import Data.List.Base using (length; _∷_)

module BinomialPowers (one : C 1# S.≈ S.1#) (mul : ∀ a b → C (a * b) S.≈ (C a S.* C b)) where
  open Powers one mul using (restrict-with)

  -- The binomial budget is exact, not merely an upper bound: it is
  -- slots (length ds) (k *ₙ h) read through slots≡choose.
  restrict-binomial : ∀ {d ds es h} (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) (U : Tensor es) →
    (∀ x → Lead h (F.act As (λ i → C (T i)) x) (U x)) → ∀ k →
    Restricts (⟨ choose ((k *ₙ h) +ₙ length ds) (length ds) ⟩⊗ power T k) (power U k)
  restrict-binomial {ds = ds} {h = h} As T U lead k =
    restrict-with As T U lead k (choose ((k *ₙ h) +ₙ length ds) (length ds))
      (≤-reflexive (slots≡choose (length ds) (k *ₙ h)))
