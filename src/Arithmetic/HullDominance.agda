{-# OPTIONS --safe --without-K #-}
-- Price dominance for a list of sites with a hull polygon.
--
-- Arithmetic.PrimeVecLamCanonical.canonical-dominance-Lam needs the width bound
-- wL ≤ q (half W*), where W* is the Crofton integral of the width of the sites. For a polygon
-- R : HullRep sites with vertices in sites, Arithmetic.HullInstantiate.hull-width-bound replaces
-- it by the perimeter bound wL ≤ q (half (Σ_edges fr ℓ)), the width of the polygon being
-- half its perimeter (Arithmetic.PolygonWidth).
--
-- Theorem `hull-dominance-Lam`. For every list x ∷ y ∷ zs of sites with such a polygon,
--       wL ≤ q (half (Σ_edges fr ℓ)),  0 ≤ wL   ⇒   wL ≤ ev (price rk (x ∷ y ∷ zs)).
module Arithmetic.HullDominance where

import Arithmetic.CroftonCanonicalFacts as CF
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.HullInstantiate as HI
import Arithmetic.HullWidthGlue as HG
open import Arithmetic.HullPolygon using (HullRep)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PrimeVecLamCanonical as PL
import Arithmetic.PrimeVecWeightEv as W
import Arithmetic.PrimeWeightRank as PW
open import Arithmetic.ProjectionChain using (Vec; edges; vertices)
open import Data.List.Base using (_∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (Σ; proj₁)

module _ (K : OrderedDomain) (E : Embedding K) (T : OrderedDomain)
         (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v))
         (D : W.DivMap K E T) (lam : ℕ → OrderedDomain.Carrier T) where
  open OrderedDomain T using (0#; 1#; _≤_)
  open W.DivMap D using (q)
  open TS.WithTotal K E tl using (price)

  hull-dominance-Lam : (λ≥0 : ∀ p → 0# ≤ lam p) (λ≥1 : ∀ p → Prime p → 1# ≤ lam p) →
    ∀ rk a P x y zs wL → ER.EqRank rk (suc (suc a)) P → All P (x ∷ y ∷ zs) →
    (R : HullRep (x ∷ y ∷ zs)) →
    (∀ {v} → v ∈ vertices (HullRep.base R) (edges (HullRep.poly R)) → v ∈ (x ∷ y ∷ zs)) →
    wL ≤ q (T3.half K E (HG.sumL K E (λ e → CP.fr K E (proj₁ (tl e))) (edges (HullRep.poly R)))) → 0# ≤ wL →
    wL ≤ W.ev K E T D (PW.Lam T lam) (price rk (x ∷ y ∷ zs))
  hull-dominance-Lam λ≥0 λ≥1 rk a P x y zs wL ER ap R vin w≤per 0≤w =
    PL.canonical-dominance-Lam K E T tl D lam λ≥0 λ≥1 rk a P x y zs wL ER ap
      (HI.WithTotal.hull-width-bound K E tl T D R vin w≤per) 0≤w
