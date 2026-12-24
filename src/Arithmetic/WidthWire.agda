{-# OPTIONS --safe --without-K #-}
-- The pair wire law of Lemma A.10, eL {p, q} ≤ 0, for the price wL over an arbitrary ordered domain.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Stated here, not at the concrete tower, so that clients do not compare the unfolded types.
-- Assumptions: `AddPoint` and `Sub` (Arithmetic.WListPrice); the proof is `WidthPriceHyps.pair-wire` (eL = 0).
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.Product.Base using (Σ)

module Arithmetic.WidthWire (M : OrderedDomain) (EM : Embedding M)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (D : DistribOverSum (Lengths.group M EM) (Lengths.scaling M EM))
  (ℓ : Vec → OrderedDomain.Carrier M) (isℓ : ∀ e → Lengths.IsLenK M EM e (ℓ e)) where

import Arithmetic.A10FlatGen as FlatGen
import Arithmetic.WListPrice as WListPrice
import Arithmetic.WidthPriceHyps as WidthPriceHyps

private
  module Len = Lengths M EM
  module WP = WListPrice Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ
  module WPH = WidthPriceHyps Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total
  module FG = FlatGen M EM total D ℓ isℓ

wire-wL : (AP : WP.AddPoint) (SB : WP.Sub) → FG.Wire WP.wL (WP.wList-ListPrice AP SB)
wire-wL = WPH.pair-wire
