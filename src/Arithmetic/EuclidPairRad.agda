{-# OPTIONS --safe --without-K #-}
-- `euclid-pair` for the Euclidean length over Rad (Arithmetic.RadicalUnion): ℓ e is the
-- length of e given by Arithmetic.RadicalUnionRoots.rad-total-length (ℓ e ≥ 0, ℓ e² = ι ‖e‖²).
-- Weights c_u ∈ Rad, directions u ∈ ℚ². See Arithmetic.EuclidPair for the certificate.
module Arithmetic.EuclidPairRad where

open import Arithmetic.OrderedDomainLength using (module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open OrderedDomain Rad using (Carrier)
open import Data.Product.Base using (proj₁; proj₂)

private module Len = Lengths Rad Rad-embedding

ℓRad : Point → Carrier
ℓRad e = proj₁ (rad-total-length e)

open import Arithmetic.EuclidPair Rad Rad-embedding Len.lengths Len.homogeneous ℓRad (λ e → proj₂ (rad-total-length e)) public
