{-# OPTIONS --safe --without-K #-}
-- Equal-rank dominance of the Crofton price with the prime-weight rank Λ_λ.
--
-- Arithmetic.PrimeVecPriceDominance.price-dominance needs a rank weight Λ with 1 ≤ Λ(r).
-- For Λ = Lam λ (Arithmetic.PrimeWeightRank) this holds when 0 ≤ λ and 1 ≤ λ(p) for
-- primes p (`Lam-≥1`).  Monotonicity of Λ (`Lam-mono`, step hypothesis
-- Λ(m) ≤ Λ(m+1)) is not used: dominance of a single-rank price needs only Λ(r) ≥ 1.
-- The remaining hypothesis is the width bound wL ≤ q(½W).
module Arithmetic.PrimeVecLamDominance where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonSectors using (sectors; orderOn) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PrimeVecPriceDominance as PD
import Arithmetic.PrimeVecWeightEv as W
import Arithmetic.PrimeWeightRank as PW
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (Σ; proj₁; proj₂)

module _ (K : OrderedDomain) (E : Embedding K) (T : OrderedDomain)
         (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v))
         (D : W.DivMap K E T) (lam : ℕ → OrderedDomain.Carrier T) where
  open OrderedDomain T using (0#; 1#; _≤_)
  open ER.WithTotal K E tl
  open TS.WithTotal K E tl using (price)
  open W.DivMap D using (q)
  private
    _≈ᶠ_ = CP._≈_ K E

  price-dominance-Lam : (λ≥0 : ∀ p → 0# ≤ lam p) (λ≥1 : ∀ p → Prime p → 1# ≤ lam p) →
    ∀ rk a P sites G W′ wL → ER.EqRank rk (suc (suc a)) P →
    All (λ s → Facts P G (proj₁ s) (proj₂ s) (orderOn (proj₁ s ⊞v proj₂ s) sites)) (sectors sites) →
    CW.quarter K E (ER.sumOver K E G (sectors sites)) ≈ᶠ W′ →
    wL ≤ q (T3.half K E W′) → 0# ≤ wL →
    wL ≤ W.ev K E T D (PW.Lam T lam) (price rk sites)
  price-dominance-Lam λ≥0 λ≥1 rk a P sites G W′ wL R fs qW w≤q 0≤w =
    PD.price-dominance K E T tl D (PW.Lam T lam) rk (suc (suc a)) P sites G W′ wL R fs qW w≤q 0≤w
      (PW.Lam-≥1 T lam λ≥0 λ≥1 a)
