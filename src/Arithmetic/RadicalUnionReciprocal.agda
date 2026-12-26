{-# OPTIONS --safe --without-K #-}
-- A reciprocal on Rad = ⋃ₙ Kₙ (Arithmetic.RadicalUnion).
--
-- Each stage Kₙ = Level.K (Lvl n) of the chain has an `Inverse`
-- (Arithmetic.RadicalReciprocalTower).  An element r ≠ 0 of the direct limit is represented
-- at its own stage k by u = val r.  Then u ≠ 0, because 0 is represented by 0 at every stage
-- and equal representatives give equal elements (`rep-≡`).  Put w = u⁻¹ in Kₖ and s = the
-- element represented by w.  The product r·s is represented by u·w = 1, so r·s = 1.
-- No decision of r = 0 is made: the inverse is defined on r together with a proof r ≢ 0.
module Arithmetic.RadicalUnionReciprocal where

import Arithmetic.PrimeVecInverseDivMap as ID
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.RadicalReciprocalTower using (Inverse; tower-inverse)
open import Arithmetic.RadicalUnion
open import Arithmetic.RadicalTowerOrder using (Level)
open import Arithmetic.PrimeRadicands using (good-primes)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Data.List.Base using (map)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)

open Union

stage-inverse : ∀ n → Inverse (Level.K (Lvl n))
stage-inverse n = tower-inverse (map ℕ→ℚ (P n)) (good-primes (P n) (proj₁ (inv n)) (proj₁ (proj₂ (inv n))))

-- r ≠ 0 forces its representative at its own stage to be ≠ 0
val-nz : ∀ r → r ≢ 0L → val r ≢ OrderedDomain.0# (Level.K (Lvl (lvl r)))
val-nz r nz e = nz (rep-≡ (self r) (subst (Rep (lvl r) 0L) (sym e) (Z.rep-elt (lvl r))))

Rad-inverse : ∀ r → r ≢ 0L → Lim
Rad-inverse r nz = norm (lvl r) (Inverse.inv (stage-inverse (lvl r)) (val r) (val-nz r nz))

Rad-inverse-r : ∀ r (nz : r ≢ 0L) → r ⊗ Rad-inverse r nz ≡ 1L
Rad-inverse-r r nz = rep-≡ (M.rep-op (self r) (norm-rep (lvl r) _))
  (subst (Rep (lvl r) 1L) (sym (Inverse.inv-r (stage-inverse (lvl r)) (val r) (val-nz r nz))) (O.rep-elt (lvl r)))

-- the hypothesis of Arithmetic.PrimeVecRadEv
Rad-reciprocal : ID.Reciprocal Rad Rad-embedding
Rad-reciprocal = record { inv = Rad-inverse ; inv-r = Rad-inverse-r }
