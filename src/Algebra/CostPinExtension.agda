{-# OPTIONS --safe --without-K #-}
-- Pin extension: adjoining one catalyst a to a saturated cost relation keeps every earlier
-- pin.  Given a lower bound s0 and an available cost u0 of a, the P-saturation Hp of the
-- saturation H
--   * is a cost relation that contains H,
--   * keeps every lower bound of a,
--   * keeps pinned every class of a finite family ys pinned for H,
--   * pins a.
-- Iterating over the classes of a finite diagram pins them all; the rational table is then
-- read from brackets (Algebra.CostSaturation.bisect) and `Arithmetic.FarkasNotNot`.
-- Source: plan/reports/R12-GLN-CAMPAIGN.md §3 (finite pinning by rational cuts).
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostPinExtension {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open CommutativeMonoid M using (Carrier)
open Saturation M R using (H; LowerBound; Pinned)
open import Algebra.CostPSaturation M R

module _ {a : Carrier} {s0 u0 : ℚ} (lb0 : LowerBound a s0) (cu0 : CostRelation.C R a u0) where
  open PSat lb0 cu0

  record PinExtension {m : ℕ} (ys : Fin m → Carrier) : Set (c ⊔ˡ p) where
    field
      contains : ∀ {x r} → H x r → Hp x r
      lb-a     : ∀ {t} → LowerBound a t → LowerBound' a t
      pin-old  : ∀ i → Pinned (ys i) → Pinned' (ys i)
      pin-a    : Pinned' a

  pin-extension : ∀ {m} (ys : Fin m → Carrier) → PinExtension ys
  pin-extension ys = record
    { contains = λ {x} {r} → H⊆Hp {x} {r}
    ; lb-a = λ lbt → lb-persist lbt
    ; pin-old = λ i py → pinned-persist py
    ; pin-a = pinned-new
    }
