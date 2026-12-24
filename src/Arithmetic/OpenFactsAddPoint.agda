{-# OPTIONS --safe --without-K #-}
-- The `AddPoint` component of `Arithmetic.WidthColOff.OpenFacts`: adding a point does not decrease
-- the half-perimeter width wL of a list. This is `Arithmetic.WListDomain.addPoint-domain`
-- (HalfMono holds over an ordered domain because multiplication by ι ½ ≥ 0 is monotone),
-- stated at the instance used by `WidthColOff` (same D, ℓ, isℓ), without importing that module.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.Product.Base using (Σ; proj₁; proj₂)

module Arithmetic.OpenFactsAddPoint (M : OrderedDomain) (EM : Embedding M)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v)) where

import Arithmetic.WListDomain as WLD
import Arithmetic.WListPrice as WListPrice

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  open Embedding EM using (ι)

  D : DistribOverSum Len.group Len.scaling
  D a u v = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) u v

  ℓ : _ → RD.Carrier
  ℓ e = proj₁ (total e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (total e)

  module WP = WListPrice Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ

addPoint-wL : WP.AddPoint
addPoint-wL = WLD.addPoint-domain M EM total
