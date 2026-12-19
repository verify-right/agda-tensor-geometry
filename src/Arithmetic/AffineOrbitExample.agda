{-# OPTIONS --safe --without-K #-}
-- Two orbits of the cycle 0 → 1 → 2 → 0, by evaluation.
--   u = (2, −3, 1) has cycle sum 0: after three steps every coordinate is back (`closed`).
--   v = (2, −3, 2) has cycle sum 1: after three steps every coordinate has gained 1 (`drifts`).
module Arithmetic.AffineOrbitExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; -_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.AffineOrbit using (S; iter)

u v x : ℕ → ℤ
u 0 = + 2
u 1 = - (+ 3)
u _ = + 1
v 0 = + 2
v 1 = - (+ 3)
v _ = + 2
x 0 = + 5
x 1 = + 7
x _ = - (+ 1)

sum-u : S 2 u ≡ + 0
sum-u = refl

sum-v : S 2 v ≡ + 1
sum-v = refl

closed₀ : iter 2 u 3 x 0 ≡ x 0
closed₀ = refl
closed₁ : iter 2 u 3 x 1 ≡ x 1
closed₁ = refl
closed₂ : iter 2 u 3 x 2 ≡ x 2
closed₂ = refl

drift₀ : iter 2 v 3 x 0 ≡ x 0 + (+ 1)
drift₀ = refl
drift₁ : iter 2 v 3 x 1 ≡ x 1 + (+ 1)
drift₁ = refl
drift₂ : iter 2 v 3 x 2 ≡ x 2 + (+ 1)
drift₂ = refl
