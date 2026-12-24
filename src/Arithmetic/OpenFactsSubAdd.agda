{-# OPTIONS --safe --without-K #-}
-- The `AddPoint` and `Sub` components of `Arithmetic.WidthColOff.OpenFacts` for any ordered domain
-- with an embedding and total lengths, applied to `Rad` with the Euclidean length at the end.
-- Stating them for a variable domain keeps Agda from unfolding `Rad` when it compares types.
-- `Arithmetic.EuclidSub.SubE` and `Arithmetic.OpenFactsAddPoint.addPoint-wL` are accepted at
-- exactly these types.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.Product.Base using (Σ; proj₁; proj₂)
import Arithmetic.EuclidSub as ES
import Arithmetic.OpenFactsAddPoint as OAP
import Arithmetic.WListPrice as WListPrice

module Arithmetic.OpenFactsSubAdd where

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

  AddPoint : Set
  AddPoint = WListPrice.AddPoint Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ

  Sub : Set
  Sub = WListPrice.Sub Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ

  addPoint : AddPoint
  addPoint = OAP.addPoint-wL M EM total

  sub : Sub
  sub = ES.SubE M EM ℓ isℓ

openFacts-AddPoint : General.AddPoint Rad Rad-embedding rad-total-length
openFacts-AddPoint = General.addPoint Rad Rad-embedding rad-total-length

openFacts-Sub : General.Sub Rad Rad-embedding rad-total-length
openFacts-Sub = General.sub Rad Rad-embedding rad-total-length
