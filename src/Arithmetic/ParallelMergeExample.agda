{-# OPTIONS --safe --without-K #-}
-- Merging the edges (1,0), (2,0), (1,1), (0,1): the two parallel edges on the
-- x-axis become (3,0); the result is strictly sorted.
module Arithmetic.ParallelMergeExample where

open import Arithmetic.ParallelMerge
open import Arithmetic.ProjectionChain using (Vec; Upper)
open import Arithmetic.UpperGeometry using (Strict)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  v : ℚ → ℚ → Vec
  v a b = a , b
  one two three : ℚ
  one = 1ℚ
  two = one Data.Rational.Base.+ one
  three = two Data.Rational.Base.+ one

merged : mergeAdj (v one 0ℚ ∷ v two 0ℚ ∷ v one one ∷ v 0ℚ one ∷ []) ≡ v three 0ℚ ∷ v one one ∷ v 0ℚ one ∷ []
merged = refl
