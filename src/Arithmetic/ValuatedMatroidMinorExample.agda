{-# OPTIONS --safe --without-K #-}
-- Local search for the 2-adic valuation of 2×2 minors of the matrix
--     ( 1 0 1 2 )
--     ( 0 1 1 4 ).
-- The minors det(c_a, c_b) of the columns are
--     {0,1}: 1   {0,2}: 1   {0,3}: 4   {1,2}: −1   {1,3}: −2   {2,3}: 2
-- with 2-adic valuations 0, 0, 2, 0, 1, 1. Starting from {0,3} (valuation 2), `optimum` returns a
-- basis of valuation 0.
module Arithmetic.ValuatedMatroidMinorExample where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Primality using (prime[2])
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Determinant ZP.+-*-commutativeRing using (Row)
open import Arithmetic.ValuatedMatroidLocal using (Subset)
open import Arithmetic.ValuatedMatroidSearch using (optimum)

row : ℤ → ℤ → Row 2
row x y fz = x
row x y (fs fz) = y

cols : Fin 4 → Row 2
cols fz = row (+ 1) (+ 0)
cols (fs fz) = row (+ 0) (+ 1)
cols (fs (fs fz)) = row (+ 1) (+ 1)
cols (fs (fs (fs fz))) = row (+ 2) (+ 4)

open import Arithmetic.ValuatedMatroidMinor 0 prime[2] cols

start : Subset 4
start fz = true
start (fs fz) = false
start (fs (fs fz)) = false
start (fs (fs (fs fz))) = true

start-basis : IsBasis start
start-basis = refl , λ ()

-- Valuations of the minors, by evaluation.
f-start : f start ≡ + 2
f-start = refl

run : Σ (Subset 4) λ B′ → IsBasis B′ × (∀ C → IsBasis C → f B′ ℤ.≤ f C)
run = optimum minor-exchange isBasis? (+ 0) (λ B _ → f-nonneg B) start start-basis

-- The optimum found has valuation 0.
f-optimum : f (proj₁ run) ≡ + 0
f-optimum = refl
