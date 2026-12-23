{-# OPTIONS --safe --without-K #-}
-- The edge (4,0) of length 4 cut at t = 1/2 has pieces of length 2 and 2.
module Arithmetic.LengthHomogeneityExample where

open import Arithmetic.EuclidLength using (IsLength)
open import Arithmetic.ConvexSplit using (scale)
open import Arithmetic.LengthHomogeneity
open import Arithmetic.LengthLaws using (ℚLengths)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; _+_; _-_; ½)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)


open import Data.Nat.Base using (ℕ)

n : ℕ → ℚ
n k = (+ k) / 1

l4 : IsLength (n 4 , 0ℚ) (n 4)
l4 = record { nonneg = toWitness {a? = 0ℚ Q.≤? n 4} tt ; square = refl }

l2 : IsLength (scale ½ (n 4 , 0ℚ)) (n 2)
l2 = record { nonneg = toWitness {a? = 0ℚ Q.≤? n 2} tt ; square = refl }

cut : n 4 ≡ n 2 + n 2
cut = split-additive ℚ-group ℚLengths ℚ-scaling ℚ-homogeneous
        (toWitness {a? = 0ℚ Q.≤? ½} tt) (toWitness {a? = ½ Q.≤? 1ℚ} tt) l4 l2 l2′
  where
  l2′ : IsLength (scale (1ℚ - ½) (n 4 , 0ℚ)) (n 2)
  l2′ = record { nonneg = toWitness {a? = 0ℚ Q.≤? n 2} tt ; square = refl }
