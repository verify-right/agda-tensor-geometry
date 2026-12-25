{-# OPTIONS --safe --without-K #-}
-- Euclidean circle integral over Rad (Arithmetic.RadicalUnion): ℓ(e) = ‖e‖ with
-- values in the ordered domain Rad, without constructive reals.
module Arithmetic.CircleIntegralEuclidRad where

open import Arithmetic.CircleIntegralOrderedDomain using (module Instance)
open import Arithmetic.EuclidPairRad using (ℓRad)
open import Arithmetic.OrderedDomainLength using (module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.Product.Base using (proj₂)

open Instance Rad Rad-embedding ℓRad (λ e → proj₂ (rad-total-length e))
  using () renaming (CI-inst to Rad-Euclid-CI; kernel to Rad-Euclid-kernel) public
