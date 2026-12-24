{-# OPTIONS --safe --without-K #-}
-- `WidthColOff.OpenFacts.ConverseT` for the width wL over any ordered domain with an embedding and total
-- lengths, applied to `Rad` with the Euclidean length last.  Mirrors `OpenFactsPrices`.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.Product.Base using (Σ; proj₁; proj₂)
import Arithmetic.OpenFactsSubAdd as OSA
import Arithmetic.WidthConverse as WC
import Arithmetic.WidthHyp as WHyp

module Arithmetic.OpenFactsConverse where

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
    module WC′ = WC Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total

  ConverseT : OSA.General.AddPoint M EM total → OSA.General.Sub M EM total → Set
  ConverseT = WH.ConverseT

  converse : (AP : OSA.General.AddPoint M EM total) (SB : OSA.General.Sub M EM total) → ConverseT AP SB
  converse = WC′.converse-wL

openFacts-Converse : (AP : OSA.General.AddPoint Rad Rad-embedding rad-total-length)
                    (SB : OSA.General.Sub Rad Rad-embedding rad-total-length) →
                    General.ConverseT Rad Rad-embedding rad-total-length AP SB
openFacts-Converse = General.converse Rad Rad-embedding rad-total-length
