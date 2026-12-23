{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeCauchySchwarzExample where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Vec.Base using (_∷_; [])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeCauchySchwarz

-- f = x₁, g = 1 on the square: Σ f g = 2, Σ f² = 2, Σ g² = 4.
f g : Data.Vec.Base.Vec Data.Bool.Base.Bool 2 → ℚ
f (b ∷ _) = if b then 1ℚ else 0ℚ
g _ = 1ℚ

_ : Σcube (λ x → f x * g x) ≡ 1ℚ + 1ℚ
_ = refl

_ = cube-cauchy-schwarz f g
