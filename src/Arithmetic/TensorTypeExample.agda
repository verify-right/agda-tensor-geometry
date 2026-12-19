{-# OPTIONS --safe --without-K #-}
-- (3,1) ⊗ (2,0): pairwise sums 5,3,3,1; total 12 = 2·4 + 2·4.
module Arithmetic.TensorTypeExample where

open import Data.List.Base using (_∷_; [])
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.TensorType using (tensorType)

example : tensorType (+ 3 ∷ + 1 ∷ []) (+ 2 ∷ + 0 ∷ []) ≡ + 5 ∷ + 3 ∷ + 3 ∷ + 1 ∷ []
example = refl
