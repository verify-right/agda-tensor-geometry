{-# OPTIONS --safe --without-K #-}
-- Equal-rank dominance of an evaluated Crofton price.
--
-- When every cut has rank r, `Arithmetic.CroftonEqualRankPrice.equal-rank-price` gives
--     price rk sites ≋ (r , half W) ∷ [].
-- Evaluating with a division map q and a rank weight Λ (Arithmetic.PrimeVecWeightEv),
--     ev (price rk sites) = q(half W)·Λ(r).
-- Hence, for a lower bound wL ≥ 0 with wL ≤ q(half W) and weight Λ(r) ≥ 1,
--     wL ≤ ev (price rk sites).
-- The hypothesis wL ≤ q(half W) is the width bound; it holds with equality when W is twice wL.
-- Apart from `Λ r ≥ 1`, nothing is assumed about Λ: the cone monotonicity of Λ is not needed.
module Arithmetic.PrimeVecPriceDominance where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonSectors using (sectors; orderOn) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PrimeVecWeightEv as W
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; proj₁; proj₂)

module _ (K : OrderedDomain) (E : Embedding K) (T : OrderedDomain)
         (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v))
         (D : W.DivMap K E T) (Λ : ℕ → OrderedDomain.Carrier T) where
  open OrderedDomain T using (0#; 1#; _≤_) renaming (Carrier to R)
  open ER.WithTotal K E tl
  open TS.WithTotal K E tl using (price)
  open W.DivMap D using (q)
  private
    _≈ᶠ_ = CP._≈_ K E

  price-dominance : ∀ rk r P sites G W′ wL → ER.EqRank rk r P →
    All (λ s → Facts P G (proj₁ s) (proj₂ s) (orderOn (proj₁ s ⊞v proj₂ s) sites)) (sectors sites) →
    CW.quarter K E (ER.sumOver K E G (sectors sites)) ≈ᶠ W′ →
    wL ≤ q (T3.half K E W′) → 0# ≤ wL → 1# ≤ Λ r →
    wL ≤ W.ev K E T D Λ (price rk sites)
  price-dominance rk r P sites G W′ wL R fs qW w≤q 0≤w 1≤Λ =
    W.equal-rank-dominance K E T D Λ {price rk sites} {r} {T3.half K E W′} {wL}
      (equal-rank-price rk r P sites G W′ R fs qW) w≤q 0≤w 1≤Λ
