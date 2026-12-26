{-# OPTIONS --safe --without-K #-}
-- Evaluation of Crofton prices in Rad (Arithmetic.RadicalUnion), given a reciprocal on Rad.
--
-- Rad is an ordered domain without an exported reciprocal, so the reciprocal is a hypothesis
-- (`Reciprocal`).  Everything else is the neutral development instantiated at K = T = Rad.
module Arithmetic.PrimeVecRadEv where

import Arithmetic.PrimeVecInverseDivMap as ID
import Arithmetic.PrimeVecPriceDominance as PD
import Arithmetic.PrimeVecWeightEv as W
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Data.Nat.Base using (ℕ)

module _ (Rc : ID.Reciprocal Rad Rad-embedding) (Λ : ℕ → OrderedDomain.Carrier Rad) where
  evRad = W.ev Rad Rad-embedding Rad (ID.divMap Rad Rad-embedding Rc) Λ

  evRad-++ = W.ev-++ Rad Rad-embedding Rad (ID.divMap Rad Rad-embedding Rc) Λ
  evRad-≋ = W.ev-≋ Rad Rad-embedding Rad (ID.divMap Rad Rad-embedding Rc) Λ

  evRad-mono = W.ev-mono Rad Rad-embedding Rad (ID.divMap Rad Rad-embedding Rc) Λ

  price-dominance-Rad = λ tl → PD.price-dominance Rad Rad-embedding Rad tl (ID.divMap Rad Rad-embedding Rc) Λ
