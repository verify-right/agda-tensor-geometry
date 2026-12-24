{-# OPTIONS --safe --without-K #-}
-- The Euclidean price on lists: the half-perimeter wL of the hull polygon is a `ListPrice`
-- (hull-inv, point, grows, sub) over any ordered domain with an embedding and total lengths,
-- applied to `Rad` with the Euclidean length last.
--
-- `AddPoint` and `Sub` are the unconditional facts of `Arithmetic.OpenFactsSubAdd`
-- (`Sub` from the calibration supplier of `Arithmetic.EuclidSub`).  The Euclidean price laws
-- of `NodeGeomHyp` for the same wL are `Arithmetic.OpenFactsPrices.openFacts-Prices`; they
-- need strict convexity of the norm, which the ℓ¹ price (`Arithmetic.WListNorms`) lacks.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.Product.Base using (Σ; proj₁; proj₂)
import Arithmetic.ListPrice as LP
import Arithmetic.OpenFactsSubAdd as OSA
import Arithmetic.WListPrice as WListPrice

module Arithmetic.OpenFactsListPrice where

module General (M : OrderedDomain) (EM : Embedding M)
               (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v)) where
  private
    module Len = Lengths M EM

    D : DistribOverSum Len.group Len.scaling
    D a u v = IsCommutativeRing.distribˡ (OrderedDomain.isCommutativeRing M) (Embedding.ι EM a) u v

    ℓ : _ → OrderedDomain.Carrier M
    ℓ e = proj₁ (total e)

    isℓ : ∀ e → Len.IsLenK e (ℓ e)
    isℓ e = proj₂ (total e)

    module WP = WListPrice Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ

  euclid-ListPrice : LP.ListPrice Len.group WP.wL
  euclid-ListPrice = WP.wList-ListPrice (OSA.General.addPoint M EM total) (OSA.General.sub M EM total)

euclid-ListPrice-Rad = General.euclid-ListPrice Rad Rad-embedding rad-total-length
