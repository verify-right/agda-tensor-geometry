{-# OPTIONS --safe --without-K #-}
-- Zero counts of block-diagonal maps (x, y) ↦ (F x, G y) on independent variables.
--
-- F : K^{ds₁} → K^{w₁} and G : K^{ds₂} → K^{w₂} multilinear. The pair map has outputs stacked
-- and vanishes at (x, y) iff F x = 0 and G y = 0. Its zero count is multiplicative:
--   Zero (F, G) = Zero F · Zero G  among N ds₁ · N ds₂ points,
-- so the bias Zero/N is multiplicative (`zero-pair`, `points-pair`). The count lemma is
-- `Counting.CountProduct.count-product`.
-- The direct sum, with single output F x + G y, is in `Tensor.AnalyticBiasSum` (any q: convolution of
-- fibre counts) and `Tensor.AnalyticBiasF2` (q = 2: the signed bias is multiplicative).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
module Tensor.AnalyticBiasProduct {q : ℕ} {_+F_ _*F_ : Fin q → Fin q → Fin q} { -F_ : Fin q → Fin q} {0F 1F : Fin q}
  (isF : IsCommutativeRing _≡_ _+F_ _*F_ -F_ 0F 1F) where

open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Product using (_×-dec_)
open import Counting.Finite using (Finite; size; count)
open import Counting.CountProduct using (finite-×; count-product)
open import Tensor.Index using (Shape)
open import Tensor.AnalyticBias isF

-- Points of the product of the two domains.
points-pair : ∀ ds₁ ds₂ → Finite (Vecs ds₁ × Vecs ds₂)
points-pair ds₁ ds₂ = finite-× (points ds₁) (points ds₂)

points-pair-size : ∀ ds₁ ds₂ → size (points-pair ds₁ ds₂) ≡ N ds₁ * N ds₂
points-pair-size ds₁ ds₂ = refl

-- Number of points (x, y) where F x = 0 and G y = 0.
ZeroPair : ∀ {w₁ w₂ ds₁ ds₂} → Map w₁ ds₁ → Map w₂ ds₂ → ℕ
ZeroPair {ds₁ = ds₁} {ds₂} F G = count (points-pair ds₁ ds₂) (λ { (x , y) → vanishes? F x ×-dec vanishes? G y })

zero-pair : ∀ {w₁ w₂ ds₁ ds₂} (F : Map w₁ ds₁) (G : Map w₂ ds₂) → ZeroPair F G ≡ Zero F * Zero G
zero-pair {ds₁ = ds₁} {ds₂} F G = count-product (points ds₁) (points ds₂) (vanishes? F) (vanishes? G)
