{-# OPTIONS --safe --without-K #-}
-- The `AddPoint` and `Sub` components of `Arithmetic.WidthColOff.OpenFacts` at the carrier Rad
-- with the Euclidean length. The parameters of `WidthColOff` are restated locally, so the module
-- does not import it. `Arithmetic.EuclidSubRad.SubE` and `Arithmetic.OpenFactsAddPoint.addPoint-wL`
-- are accepted at exactly these types.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.Product.Base using (proj₁; proj₂)
import Arithmetic.EuclidSubRad as ESR
import Arithmetic.OpenFactsAddPoint as OAP
import Arithmetic.WListPrice as WListPrice

module Arithmetic.OpenFactsSubAdd where

private
  module RD = OrderedDomain Rad
  module Len = Lengths Rad Rad-embedding
  open Embedding Rad-embedding using (ι)

  D : DistribOverSum Len.group Len.scaling
  D a u v = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) u v

  ℓ : _ → RD.Carrier
  ℓ e = proj₁ (rad-total-length e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (rad-total-length e)

  module WP = WListPrice Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ

openFacts-AddPoint : WP.AddPoint
openFacts-AddPoint = OAP.addPoint-wL Rad Rad-embedding rad-total-length

openFacts-Sub : WP.Sub
openFacts-Sub = ESR.SubE
