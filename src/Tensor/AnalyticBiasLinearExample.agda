{-# OPTIONS --safe --without-K #-}
-- Post-composition over 𝔽₂ (`post-zero`).
-- diag(z, x) = diag(z₁, z₂, z₁+z₂)·x has 14 zeros among 32 points. Summing its three outputs
-- (λ = (1 1 1)) gives one output that vanishes on more points.
module Tensor.AnalyticBiasLinearExample where

open import Data.Nat.Base using (_≤_)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; i; isField)
open import Tensor.AnalyticBias isField using (Zero)
open import Tensor.AnalyticBiasExample using (diag)
open import Tensor.AnalyticBiasLinear isField

sum-outputs : Fin 1 → Fin 3 → F
sum-outputs _ _ = i

summed-zeros : Zero (post sum-outputs diag) ≡ 20
summed-zeros = refl

enlarged : Zero diag ≤ Zero (post sum-outputs diag)
enlarged = post-zero sum-outputs diag
