{-# OPTIONS --safe --without-K #-}
-- Zero counts over 𝔽₄ = 𝔽₂(ω).
--
-- The bilinear form B(x,y) = x₁y₁ + x₂y₂ on 𝔽₄² × 𝔽₄² has
-- 76 zeros: for each x ≠ 0 the form y ↦ B(x,y) has a kernel of size 4 (one linear condition on
-- 𝔽₄²); for x = 0 all 16 y. Total 16 + 15·4 = 76 of N = 256.
module Tensor.AnalyticBiasF4Example where

open import Data.Nat.Base using (_*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.F4 using (K; k0; k1; isField₄)
open import Tensor.AnalyticBias isField₄

-- One output coordinate: B(x,y) = x₁y₁ + x₂y₂.
dotForm : Map 1 (2 ∷ 2 ∷ [])
dotForm _ (zero , (zero , tt)) = k1
dotForm _ (suc zero , (suc zero , tt)) = k1
dotForm _ _ = k0

dot-zeros : Zero dotForm ≡ 76
dot-zeros = refl

dot-points : N (2 ∷ 2 ∷ []) ≡ 256
dot-points = refl
