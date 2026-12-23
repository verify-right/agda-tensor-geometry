{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeWalshExample where

open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeWalsh
open import Arithmetic.CubeSums using (sumV)

-- f(0) = 1, f(1) = 3 on the one-dimensional cube.
f : Vec Bool 1 → ℚ
f (b ∷ []) = if b then 1ℚ + 1ℚ + 1ℚ else 1ℚ

-- f̂(0) = 4, f̂(1) = −2.
_ : W f (false ∷ []) ≡ 1ℚ + 1ℚ + 1ℚ + 1ℚ
_ = refl

_ : W f (true ∷ []) ≡ - (1ℚ + 1ℚ)
_ = refl

-- Σ f̂² = 20 = 2 · Σ f².
_ = parseval f f
_ = W-W f (true ∷ [])
