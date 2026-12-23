{-# OPTIONS --safe --without-K #-}
-- Zero counts over 𝔽₂ (computed by `refl`).
--
-- 1. A 2×2 matrix of rank 1 (d = 1) has 2^(2-1) = 2 zeros among 4 points.
-- 2. F(z,x) = diag(z₁, z₂, z₁+z₂)·x on 𝔽₂² × 𝔽₂³ → 𝔽₂³ has 14 zeros among 32 points,
--    although each M(z) has rank ≤ 2: the zeros are Σ_z 2^(3-rank M(z)) = 8 + 2 + 2 + 2.
-- 3. The zero tensor has Zero = N; a nonzero one does not.
-- 4. Halving: B(R)² ≥ B(T) with Zero T = 14, N = 32 holds for Zero R = 22 (14·32 = 448 ≤ 484 = 22·22) but not for 21 (441).
module Tensor.AnalyticBiasExample where

open import Data.Nat.Base using (ℕ; _*_; _≤_; _<_)
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; _⊕_; _⊗_; ⊖_; isField)
open import Tensor.AnalyticBias isField
open import Tensor.BiasHalving

-- Rank-1 matrix [[1,1],[0,0]] as the map x ↦ Mx with two output coordinates.
rank1 : Map 2 (2 ∷ [])
rank1 zero (_ , tt) = i
rank1 (suc zero) (_ , tt) = o
rank1 (suc (suc ())) _

matrix-zeros : Zero rank1 ≡ 2
matrix-zeros = refl

matrix-points : N (2 ∷ []) ≡ 4
matrix-points = refl

-- F(z,x) = diag(z₁, z₂, z₁+z₂)·x.
diag : Map 3 (2 ∷ 3 ∷ [])
diag zero (zero , (zero , tt)) = i
diag (suc zero) (suc zero , (suc zero , tt)) = i
diag (suc (suc zero)) (_ , (suc (suc zero) , tt)) = i
diag _ _ = o

diag-zeros : Zero diag ≡ 14
diag-zeros = refl

diag-points : N (2 ∷ 3 ∷ []) ≡ 32
diag-points = refl

zero-map : Map 1 (2 ∷ [])
zero-map _ _ = o

zero-map-zeros : Zero zero-map ≡ N (2 ∷ [])
zero-map-zeros = zero-all zero-map (λ _ _ → refl)

nonzero-not-full : Zero rank1 ≡ N (2 ∷ []) → ⊥
nonzero-not-full ()

-- Zero ≥ 1 from the general theorem.
diag-positive : 1 ≤ Zero diag
diag-positive = zero-≥1 diag

halving-example : Halves 22 14 32
halving-example = from-yes (14 * 32 ≤? 22 * 22)

strict-example : 14 < 22
strict-example = halves-strict {ZR = 22} {t = 13} {N = 32} (from-yes (15 ≤? 32)) halving-example
