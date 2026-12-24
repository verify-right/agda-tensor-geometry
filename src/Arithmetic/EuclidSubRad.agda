{-# OPTIONS --safe --without-K #-}
-- Euclidean `Sub` over the radical field Rad.
open import Arithmetic.EuclidPairRad using (ℓRad)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Data.Product.Base using (proj₂)
module Arithmetic.EuclidSubRad where
open import Arithmetic.EuclidSub Rad Rad-embedding ℓRad (λ e → proj₂ (rad-total-length e)) public
