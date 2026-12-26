{-# OPTIONS --safe --without-K #-}
-- Crofton-price evaluation in Rad with the rank weight Λ_λ built from prime weights λ.
--
-- Instantiates Arithmetic.PrimeVecRadEv at the reciprocal of Arithmetic.RadicalUnionReciprocal
-- and Λ = Arithmetic.PrimeWeightRank.Lam.  Monotonicity is obtained by passing
-- `Lam-mono Rad lam step` (step : Λ(m) ≤ Λ(m+1), an explicit hypothesis) to
-- `Arithmetic.PrimeVecRadEv.evRad-mono`.
module Arithmetic.PrimeVecRadLambda where

import Arithmetic.PrimeVecRadEv as R
open import Arithmetic.PrimeWeightRank using (Lam)
open import Arithmetic.RadicalUnion using (Rad)
open import Arithmetic.RadicalUnionReciprocal using (Rad-reciprocal)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Data.Nat.Base using (ℕ)

module _ (lam : ℕ → OrderedDomain.Carrier Rad) where
  evΛ = R.evRad Rad-reciprocal (Lam Rad lam)
  evΛ-++ = R.evRad-++ Rad-reciprocal (Lam Rad lam)
  evΛ-≋ = R.evRad-≋ Rad-reciprocal (Lam Rad lam)
