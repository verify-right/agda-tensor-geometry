{-# OPTIONS --safe --without-K #-}

-- Repeated positions do not affect a Crofton price when each prefix
-- rank depends only on membership. Within a sector, duplicate positions
-- contribute zero gaps. Recomputing the sectors can change the lengths
-- of the boundary vectors, but preserves their directions and weights.
module Arithmetic.CroftonPriceDedup where

open import Arithmetic.CroftonCalibration using (append-cong; calibrate-cong)
open import Arithmetic.CroftonDedupCuts using (SetDet)
open import Arithmetic.CroftonDedupOrder using (dedupSites; _≟v_)
import Arithmetic.CroftonDedupSector as DS
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonRefine using (SiteCompat)
open import Arithmetic.CroftonSectorAlignment using (SameSector; dedup-sectors)
import Arithmetic.CroftonSectorScale as Scale
open import Arithmetic.CroftonSectors using (sectors)
open import Arithmetic.CroftonSiteCompat using (sectors-siteCompat)
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.List.Base using ([]; _∷_; concatMap)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-deduplicate⁻)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (refl)

private
  compatible : ∀ sites {s} → s ∈ sectors sites → SiteCompat (dedupSites sites) s
  compatible sites {a , b} mem p q mp mq =
    sectors-siteCompat sites mem p q
      (∈-deduplicate⁻ _≟v_ sites mp) (∈-deduplicate⁻ _≟v_ sites mq)

module WithTotal (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open DS.WithTotal K E tl using (original-sector-dedup)
  open Scale.WithTotal K E tl using (sector-scale)
  open TS.WithTotal K E tl using (sectorTerms; price)

  private
    infix 4 _≋_
    _≋_ = TS._≋_ K E
    coeff = TS.coeff K E

    matched : ∀ rk → SetDet rk → ∀ sites s t → s ∈ sectors sites → SameSector s t →
      sectorTerms rk sites s ≋ sectorTerms rk (dedupSites sites) t
    matched rk sd sites s@(a , b) t mem st n =
      CP.≈-trans K E {coeff n (sectorTerms rk sites s)}
        {coeff n (sectorTerms rk ds s)} {coeff n (sectorTerms rk ds t)}
        (original-sector-dedup rk sd sites {a} {b} mem n)
        (sector-scale rk ds s t (compatible sites mem) st n)
      where ds = dedupSites sites

    collect : ∀ rk → SetDet rk → ∀ sites ss ts →
      (∀ {s} → s ∈ ss → s ∈ sectors sites) → Pointwise SameSector ss ts →
      concatMap (sectorTerms rk sites) ss ≋ concatMap (sectorTerms rk (dedupSites sites)) ts
    collect rk sd sites [] [] inc [] n = refl
    collect rk sd sites (s ∷ ss) (t ∷ ts) inc (st ∷ rest) =
      append-cong K E {sectorTerms rk sites s} {sectorTerms rk ds t}
        {concatMap (sectorTerms rk sites) ss} {concatMap (sectorTerms rk ds) ts}
        (matched rk sd sites s t (inc (here refl)) st)
        (collect rk sd sites ss ts (λ h → inc (there h)) rest)
      where ds = dedupSites sites

  price-dedup : ∀ rk → SetDet rk → ∀ sites →
    price rk sites ≋ price rk (dedupSites sites)
  price-dedup rk sd sites =
    calibrate-cong K E {concatMap (sectorTerms rk sites) (sectors sites)}
      {concatMap (sectorTerms rk ds) (sectors ds)}
      (collect rk sd sites (sectors sites) (sectors ds) (λ h → h) (dedup-sectors sites))
    where ds = dedupSites sites
