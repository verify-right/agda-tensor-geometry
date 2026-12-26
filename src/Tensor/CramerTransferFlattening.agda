{-# OPTIONS --safe --without-K #-}
-- Cramer transfer for flattening rank over F₂ (2 × 4 flattenings).
--
-- Instance of `Tensor.CramerTransferUnit.admissible-cramer-transfer` at the admissible
-- functional `Tensor.AdmissibleFlattening.flattening` over F₂.  The scalar p/q is taken as
-- the residue of p mod 2, which equals p/q in F₂ whenever q is odd; the cost of a coefficient
-- is 1 because rank is scale invariant, so the bound is rank(B^⊗m) ≤ (Σᵢ rank Cᵢ)^m.
module Tensor.CramerTransferFlattening where

open import Data.Integer.Base using (ℤ; ∣_∣)
open import Data.Fin.Base using (Fin; fromℕ<)
open import Data.Nat.DivMod using (m%n<n)
import Freyd.F2 as F2
open import Tensor.AdmissibleFlattening F2.isField F2.inverse F2.nontrivial 2 4 using (flattening)
import Tensor.CramerTransferUnit as U

frac₂ : ℤ → ℤ → Fin 2
frac₂ p _ = fromℕ< (m%n<n ∣ p ∣ 2)

flattening-cramer-transfer = U.admissible-cramer-transfer flattening frac₂
