{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubePerturbExample where

open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (_∷_; [])
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _+_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeSlicing
open import Arithmetic.CubePerturb

-- ℓ = x₁ − ½ on the square: every vertex value is ±½, so ε < ½ works,
-- and Far reads off the strict signs.
G : Fin 1 → _
G _ = (1ℚ ∷ 0ℚ ∷ []) , ½

-- The computed ε is positive and below every nonzero vertex value.
_ = perturb-forms 2 1 G
