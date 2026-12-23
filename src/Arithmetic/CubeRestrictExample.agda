{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeRestrictExample where

open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeMultilinear using (eval)
open import Arithmetic.CubeRestrict

-- p(x₀,x₁) = 1 + 2x₀x₁ restricted to x₀ = 1 is 1 + 2x₁.
c : Vec Bool 2 → ℚ
c (false ∷ false ∷ []) = 1ℚ
c (true ∷ true ∷ [])   = 1ℚ + 1ℚ
c _                    = 0ℚ

_ : eval (restrict true c) (true ∷ []) ≡ 1ℚ + 1ℚ + 1ℚ
_ = refl

_ = restrict-eval true c (true ∷ [])
