{-# OPTIONS --safe --without-K #-}
-- Restriction of a one-leg map over 𝔽₂ (`restrict-zero`).
-- F = rank1 (two outputs, x ↦ (x₁+x₂, 0)) has Zero F = 2 of 4 points. Restricting along the 1×2 matrix
-- L = (1 0) gives F′(y) = (y, 0) with Zero F′ = 1 of 2 points: 2·2 ≤ 1·4 with equality.
-- L = 0 gives F′ = 0, Zero F′ = 2 of 2: 2·2 ≤ 2·4.
module Tensor.AnalyticBiasRestrictExample where

open import Data.Nat.Base using (_*_; _≤_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Tensor.AnalyticBias isField using (Zero; N)
open import Tensor.AnalyticBiasExample using (rank1)
open import Tensor.AnalyticBiasRestrict isField inverse nontrivial

L₁ L₀ : Fin 1 → Fin 2 → F
L₁ _ zero = i
L₁ _ (suc _) = o
L₀ _ _ = o

restricted-zeros : Zero (restrict L₁ rank1) ≡ 1
restricted-zeros = refl

zero-restriction-zeros : Zero (restrict L₀ rank1) ≡ 2
zero-restriction-zeros = refl

monotone₁ : Zero rank1 * N (1 ∷ []) ≤ Zero (restrict L₁ rank1) * N (2 ∷ [])
monotone₁ = restrict-zero L₁ rank1

monotone₀ : Zero rank1 * N (1 ∷ []) ≤ Zero (restrict L₀ rank1) * N (2 ∷ [])
monotone₀ = restrict-zero L₀ rank1
