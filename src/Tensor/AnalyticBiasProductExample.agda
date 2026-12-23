{-# OPTIONS --safe --without-K #-}
-- The rank-1 matrix of `AnalyticBiasExample` (2 zeros among 4 points) paired with the diagonal
-- map (14 zeros among 32 points) has 2·14 = 28 zeros among 4·32 = 128 points over 𝔽₂.
module Tensor.AnalyticBiasProductExample where

open import Data.Nat.Base using (_*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (isField)
open import Tensor.AnalyticBias isField
open import Tensor.AnalyticBiasProduct isField
open import Tensor.AnalyticBiasExample using (rank1; diag; matrix-zeros; diag-zeros)

pair-zeros : ZeroPair rank1 diag ≡ 28
pair-zeros = refl

pair-factor : ZeroPair rank1 diag ≡ Zero rank1 * Zero diag
pair-factor = zero-pair rank1 diag
