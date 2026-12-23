{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeDegreeExample where

open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeMultilinear using (Kron; eval)
open import Arithmetic.CubeWalsh using (W)
open import Arithmetic.CubeDegree

-- x = ½ − ½χ₁: the Walsh coefficient of x on χ₁ is −½.
_ : Kron ρk (true ∷ []) (true ∷ []) ≡ - ½
_ = refl

-- The constant polynomial 1 (coefficient 1 on ∅, 0 on {1}) has degree 0,
-- hence no Walsh mass on {1}.
c : Vec Bool 1 → ℚ
c (b ∷ []) = if b then 0ℚ else 1ℚ

_ = eval-Fdeg 0 c (λ { (false ∷ []) () ; (true ∷ []) _ → refl }) (true ∷ [])
