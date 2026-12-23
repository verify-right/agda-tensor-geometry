{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeMultilinearExample where

open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeMultilinear

-- p(x) = 1 + 2x on the one-dimensional cube.
c : Vec Bool 1 → ℚ
c (b ∷ []) = if b then 1ℚ + 1ℚ else 1ℚ

_ : eval c (true ∷ []) ≡ 1ℚ + 1ℚ + 1ℚ
_ = refl

_ : eval c (false ∷ []) ≡ 1ℚ
_ = refl

-- Möbius inversion recovers the coefficient of x from the values p(0), p(1).
_ = mobius-eval c (true ∷ [])
_ = eval-inj c c (λ _ → refl) (false ∷ [])
