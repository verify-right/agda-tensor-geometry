{-# OPTIONS --safe --without-K #-}
-- Unconditional Λ price dominance in Rad = ⋃ₙ Kₙ (Arithmetic.RadicalUnion).
--
-- Arithmetic.HullDominanceUnconditional at K := Rad, with the reciprocal
-- Arithmetic.RadicalUnionReciprocal.Rad-reciprocal and the total lengths `rad-total-length`.
-- Only lam ≥ 0 and lam p ≥ 1 on primes remain as hypotheses.
module Arithmetic.HullDominanceRad where

import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.HullDominanceUnconditional as HU
open import Arithmetic.HullPolygon using (HullRep)
open import Arithmetic.OrderedDomain using (OrderedDomain)
import Arithmetic.PrimeVecInverseDivMap as ID
import Arithmetic.PrimeVecWeightEv as W
import Arithmetic.PrimeWeightRank as PW
open import Arithmetic.ProjectionChain using (edges; vertices)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionReciprocal using (Rad-reciprocal)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.List.Base using (_∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)

open OrderedDomain Rad using (_≤_; 0#; 1#)

hull-dominance-Lam-Rad : (lam : ℕ → OrderedDomain.Carrier Rad)
  (λ≥0 : ∀ p → 0# ≤ lam p) (λ≥1 : ∀ p → Prime p → 1# ≤ lam p) →
  ∀ rk a P x y zs → ER.EqRank rk (suc (suc a)) P → All P (x ∷ y ∷ zs) →
  (R : HullRep (x ∷ y ∷ zs)) →
  (∀ {v} → v ∈ vertices (HullRep.base R) (edges (HullRep.poly R)) → v ∈ (x ∷ y ∷ zs)) →
  HU.hullWidth Rad Rad-embedding Rad-reciprocal rad-total-length lam R
    ≤ W.ev Rad Rad-embedding Rad (ID.divMap Rad Rad-embedding Rad-reciprocal) (PW.Lam Rad lam)
        (TS.WithTotal.price Rad Rad-embedding rad-total-length rk (x ∷ y ∷ zs))
hull-dominance-Lam-Rad lam =
  HU.hull-dominance-Lam-unconditional Rad Rad-embedding Rad-reciprocal rad-total-length lam
