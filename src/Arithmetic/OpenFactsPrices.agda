{-# OPTIONS --safe --without-K #-}
-- `WidthColOff.OpenFacts.PricesT` for the width wL over any ordered domain with an embedding and total
-- lengths (strict convexity: `OrderedDomainStrict`), applied to `Rad` with the Euclidean length last.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.Product.Base using (Σ; proj₁; proj₂)
import Arithmetic.OpenFactsSubAdd as OSA
import Arithmetic.OrderedDomainStrict as ODS
import Arithmetic.WidthGeomAt as WGA
import Arithmetic.WidthHyp as WHyp
import Arithmetic.WidthPrices as WPr
import Arithmetic.WListPrice as WListPrice

module Arithmetic.OpenFactsPrices where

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

    module WH = WHyp Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total
    module WGA′ = WGA Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total
    module WPr′ = WPr Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total

    SS : WGA′.StrictSegments
    SS = record { strict = λ {p} {z} {q} {a} {b} {c} → ODS.ordered-strict M EM {p} {z} {q} {a} {b} {c} }

  PricesT : OSA.General.AddPoint M EM total → OSA.General.Sub M EM total → Set
  PricesT = WH.PricesT

  prices : (AP : OSA.General.AddPoint M EM total) (SB : OSA.General.Sub M EM total) → PricesT AP SB
  prices = WPr′.prices-wL SS

openFacts-Prices : (AP : OSA.General.AddPoint Rad Rad-embedding rad-total-length)
                  (SB : OSA.General.Sub Rad Rad-embedding rad-total-length) →
                  General.PricesT Rad Rad-embedding rad-total-length AP SB
openFacts-Prices = General.prices Rad Rad-embedding rad-total-length
