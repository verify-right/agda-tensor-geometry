{-# OPTIONS --safe --without-K #-}
-- Arithmetic.PrimeVecLamDominance.price-dominance-Lam for every list of at least two sites,
-- without the sector hypotheses `Facts` and `quarter`: they are discharged by
-- Arithmetic.CroftonCanonicalFacts. The only geometric hypothesis left is the width bound
-- wL ≤ q (half W*), where W* is the Crofton integral of the width of the site list.
module Arithmetic.PrimeVecLamCanonical where

import Arithmetic.CroftonCanonicalFacts as CF
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PrimeVecWeightEv as W
import Arithmetic.PrimeWeightRank as PW
open import Data.List.Base using (_∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (Σ)

module _ (K : OrderedDomain) (E : Embedding K) (T : OrderedDomain)
         (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v))
         (D : W.DivMap K E T) (lam : ℕ → OrderedDomain.Carrier T) where
  open OrderedDomain T using (0#; 1#; _≤_)
  open W.DivMap D using (q)
  open TS.WithTotal K E tl using (price)

  canonical-dominance-Lam : (λ≥0 : ∀ p → 0# ≤ lam p) (λ≥1 : ∀ p → Prime p → 1# ≤ lam p) →
    ∀ rk a P x y zs wL → ER.EqRank rk (suc (suc a)) P → All P (x ∷ y ∷ zs) →
    wL ≤ q (T3.half K E (CF.W* K E tl (x ∷ y ∷ zs))) → 0# ≤ wL →
    wL ≤ W.ev K E T D (PW.Lam T lam) (price rk (x ∷ y ∷ zs))
  canonical-dominance-Lam λ≥0 λ≥1 rk a P x y zs wL R ap w≤q 0≤w =
    CF.canonical-dominance K E tl T D (PW.Lam T lam) rk (suc (suc a)) P x y zs wL R ap w≤q 0≤w
      (PW.Lam-≥1 T lam λ≥0 λ≥1 a)
