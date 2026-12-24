{-# OPTIONS --safe --without-K #-}
-- `euclid-supplier` and unconditional `euclid-pairD` for the Euclidean length over Rad
-- (Arithmetic.RadicalUnion), with calibration directions in Rad².
module Arithmetic.EuclidSupplierRad where

open import Arithmetic.EuclidPairRad using (ℓRad)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.Product.Base using (proj₂)

open import Arithmetic.EuclidSupplierPair Rad Rad-embedding ℓRad (λ e → proj₂ (rad-total-length e)) public
