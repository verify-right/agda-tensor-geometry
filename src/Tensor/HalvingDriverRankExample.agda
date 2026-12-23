{-# OPTIONS --safe --without-K #-}
-- Halving driver in the rank model with q = 2, n = 3 (N = 8): certificate lengths by computation.
module Tensor.HalvingDriverRankExample where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin.Base using (Fin; fromℕ) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.BiasHalving using (ARankLE)
open import Tensor.HalvingDriverRank 2 3 (s≤s (s≤s z≤n))

-- rank 2: zero count 2 of 8, analytic rank ≤ 2/1.
rank2 : Fin 4
rank2 = fs (fs fz)

bound2 : ARankLE 2 N (Z rank2) 2 1
bound2 = ≤-refl

len2 : proj₁ (matrix-driver rank2 2 1 bound2) ≡ 2
len2 = refl

-- rank 3: zero count 1 of 8, analytic rank ≤ 3/1.
bound3 : ARankLE 2 N (Z (fs (fs (fs fz)))) 3 1
bound3 = ≤-refl

len3 : proj₁ (matrix-driver (fs (fs (fs fz))) 3 1 bound3) ≡ 3
len3 = refl

-- rank 0: zero count N; empty certificate.
len0 : proj₁ (matrix-driver fz 0 1 ≤-refl) ≡ 0
len0 = refl
