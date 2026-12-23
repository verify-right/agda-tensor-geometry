{-# OPTIONS --safe --without-K #-}
-- Slice rank over (ℕ, +, *).
module Tensor.SliceRankExample where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (+-*-semiring)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using ([])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.SliceRank +-*-semiring

-- The identity-like diagonal tensor of size 3 is a sum of 3 slices, and its value is the Kronecker product.
Δ3-value : Δ 3 (fs fz) (fs fz) (fs fz) ≡ 1
Δ3-value = refl

Δ3-off : Δ 3 fz (fs fz) fz ≡ 0
Δ3-off = refl

Δ3≤3 : SliceRank≤ (Δ 3) 3
Δ3≤3 = diagonal≤ 3

-- Restriction to the first two indices of each axis: slice rank still ≤ 3.
Δ2-in-Δ3 : SliceRank≤ (restrict {3} {3} {3} {2} {2} {2} (λ i → fs i) (λ i → fs i) (λ i → fs i) (Δ 3)) 3
Δ2-in-Δ3 = restrict-slice (λ i → fs i) (λ i → fs i) (λ i → fs i) Δ3≤3

-- The zero tensor has slice rank 0.
zero-tensor : SliceRank≤ {1} {1} {1} (λ _ _ _ → 0) 0
zero-tensor = [] , λ _ _ _ → refl

-- A 2 × 2 × 1 tensor is a sum of at most 1 slice along z.
M : Tensor 2 2 1
M x y z = 1
M≤1 : SliceRank≤ M 1
M≤1 = slice≤ᶻ M
