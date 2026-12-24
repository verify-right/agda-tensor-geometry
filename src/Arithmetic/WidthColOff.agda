{-# OPTIONS --safe --without-K #-}
-- The fields `Hy` and `pair-wire` of `A10AllFinal6.Hyps⁺⁺` for the price wL, over an arbitrary ordered domain.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `A10ColOffData` names the hypotheses opaquely (`HypU`, `WireU`). The terms are built here, in the
-- domain-generic module, from `WidthHyp.hyp-wL` and `WidthWire.wire-wL`; the concrete tower only applies them.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.A10Limit using (HasRoots)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (Σ; _×_; proj₁; proj₂)
import Arithmetic.ListPrice as LP
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.WidthColOff (M : OrderedDomain) (EM : Embedding M)
  (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) where

import Arithmetic.A10ColOffData as ColOff
import Arithmetic.WListPrice as WListPrice
import Arithmetic.WidthHyp as WidthHyp
import Arithmetic.WidthWire as WidthWire

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  open Embedding EM using (ι)

  D : DistribOverSum Len.group Len.scaling
  D a u v = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) u v

  ℓ : Vec → RD.Carrier
  ℓ e = proj₁ (total e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (total e)

  module WP = WListPrice Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ
  module WH = WidthHyp Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total
  module WW = WidthWire M EM total D ℓ isℓ
  module CO = ColOff M EM NI hr total cx cy ρ 0<ρ x xs

PricesT : WP.AddPoint → WP.Sub → Set
PricesT = WH.PricesT

ConverseT : WP.AddPoint → WP.Sub → Set
ConverseT = WH.ConverseT

opaque
  unfolding CO.HypU
  hy-wL : (AP : WP.AddPoint) (SB : WP.Sub) → PricesT AP SB → ConverseT AP SB → CO.HypU WP.wL (WP.wList-ListPrice AP SB)
  hy-wL = WH.hyp-wL

opaque
  unfolding CO.WireU
  wire-wL : (AP : WP.AddPoint) (SB : WP.Sub) → CO.WireU WP.wL (WP.wList-ListPrice AP SB)
  wire-wL = WW.wire-wL

-- The open facts: `AddPoint`, `Sub` and the Euclidean price and converse laws of wL.
-- A Σ-type, not a record: the field types are large and a record would normalise them.
OpenFacts : Set
OpenFacts = Σ WP.AddPoint λ AP → Σ WP.Sub λ SB → PricesT AP SB × ConverseT AP SB

module _ (O : OpenFacts) where
  private
    AP = proj₁ O
    SB = proj₁ (proj₂ O)

  listPrice : LP.ListPrice Len.group WP.wL
  listPrice = WP.wList-ListPrice AP SB

  hy : CO.HypU WP.wL listPrice
  hy = hy-wL AP SB (proj₁ (proj₂ (proj₂ O))) (proj₂ (proj₂ (proj₂ O)))

  wire : CO.WireU WP.wL listPrice
  wire = wire-wL AP SB
