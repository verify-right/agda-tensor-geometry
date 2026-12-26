{-# OPTIONS --safe --without-K #-}

-- A placement can list one point per leg, including repetitions.
-- Evaluating the formal price gives the same prime vector after deduplication.
-- For a push, the ranks agree on any common list of test sites.
open import Data.Nat.Base using (ℕ)
module Arithmetic.PreflatSitePrice (k : ℕ) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonDedupOrder using (dedupSites)
import Arithmetic.CroftonPriceDedup as D
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PreflatPosition k using (Place; push∗; _∘ʰ_)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k using (Obj)
open import Arithmetic.PreflatSiteRank k using (siteRank; siteRank-set; siteRank-push)
import Arithmetic.PrimeVecEvFrac as V
open import Data.List.Base using (List; tabulate)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; subst)

import Arithmetic.CroftonRankCongruence as C

module WithTotal (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open D.WithTotal K E tl using (price-dedup)
  open C.WithTotal K E tl using (price-rank-cong)
  open TS.WithTotal K E tl using (price)
  private
    infix 4 _≐_
    _≐_ = V._≐_ K E
    ev = V.ev K E

  value : Place Point → Obj → List Point → V.Vec K E
  value y X sites = ev (price (siteRank y X) sites)

  value-dedup : ∀ y X sites → value y X sites ≐ value y X (dedupSites sites)
  value-dedup y X sites =
    V.ev-≋ K E {price (siteRank y X) sites} {price (siteRank y X) (dedupSites sites)}
      (price-dedup (siteRank y X) (siteRank-set y X) sites)

  value-push : ∀ y h X sites → value y (push∗ h X) sites ≡ value (y ∘ʰ h) X sites
  value-push y h X sites = cong ev
    (price-rank-cong (siteRank y (push∗ h X)) (siteRank (y ∘ʰ h) X) (siteRank-push y h X) sites)

  -- This isolates the remaining change of site list for the push law.
  push-dedup : ∀ y h X →
    value y (push∗ h X) (tabulate y) ≐ value (y ∘ʰ h) X (dedupSites (tabulate y))
  push-dedup y h X = subst (λ v → v ≐ value (y ∘ʰ h) X (dedupSites (tabulate y)))
    (sym (value-push y h X (tabulate y))) (value-dedup (y ∘ʰ h) X (tabulate y))
