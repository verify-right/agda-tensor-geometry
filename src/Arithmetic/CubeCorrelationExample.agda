{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeCorrelationExample where

open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeWeighted
open import Arithmetic.CubeCorrelation

-- P = {∅, {0}, {1}} = {x : ¬(x₀ ∧ x₁)}: a down-set of {0,1}².
P : Pred 2
P (a ∷ b ∷ []) = not (a ∧ b)

_ : count P ≡ 1ℚ + 1ℚ + 1ℚ
_ = refl

down-P : DownClosed P
down-P (false ∷ _ ∷ [])    _ _ _ = refl
down-P (true ∷ false ∷ []) _ _ _ = refl
down-P (true ∷ true ∷ [])  (false ∷ _ ∷ [])    () _
down-P (true ∷ true ∷ [])  (true ∷ false ∷ []) () _
down-P (true ∷ true ∷ [])  (true ∷ true ∷ [])  _ ()

-- 3·3 ≤ 3·4.
_ = kleitman P P down-P down-P
