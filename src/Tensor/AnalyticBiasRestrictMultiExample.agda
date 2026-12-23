{-# OPTIONS --safe --without-K #-}
-- Two-leg restriction over 𝔽₂ (`restrict-zero-multi`).
-- diag(z, x) = diag(z₁, z₂, z₁+z₂)·x has 14 zeros among 32 points (see `Tensor.AnalyticBiasExample`).
-- Restricting leg 1 along the 1×2 matrix (1 0) and leg 2 along the 2×3 projection (x ↦ (x₁, x₂)) gives a
-- map on 𝔽₂ × 𝔽₂² with 8 points and 6 zeros: 14/32 ≤ 6/8, i.e. 14·8 ≤ 6·32.
module Tensor.AnalyticBiasRestrictMultiExample where

open import Data.Nat.Base using (_*_; _≤_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Tensor.AnalyticBias isField using (Zero; N; R)
open import Tensor.AnalyticBiasExample using (diag)
open import Tensor.AnalyticBiasRestrictMulti isField inverse nontrivial
open import Tensor.Finite R using (Maps) renaming (_∷_ to _∷ᵐ_; [] to []ᵐ)

L₁ : Fin 1 → Fin 2 → F
L₁ _ zero = i
L₁ _ (suc _) = o

L₂ : Fin 2 → Fin 3 → F
L₂ zero zero = i
L₂ (suc zero) (suc zero) = i
L₂ _ _ = o

Λ : Maps (1 ∷ 2 ∷ []) (2 ∷ 3 ∷ [])
Λ = L₁ ∷ᵐ (L₂ ∷ᵐ []ᵐ)

restricted-zeros : Zero (actMap Λ diag) ≡ 6
restricted-zeros = refl

monotone : Zero diag * N (1 ∷ 2 ∷ []) ≤ Zero (actMap Λ diag) * N (2 ∷ 3 ∷ [])
monotone = restrict-zero-multi Λ diag
