{-# OPTIONS --safe --without-K #-}
-- The run (3,0), (0,4) has length 3 + 4 = 7 and sum (3,4) of length 5.
-- Replacing it by its chord lowers the perimeter from 7 to 5.
module Arithmetic.PolygonPerimeterExample where

open import Arithmetic.EuclidLength using (IsLength)
open import Arithmetic.LengthLaws using (ℚLengths)
open import Arithmetic.OrderedGroup using (ℚ-group)
open import Arithmetic.PolygonPerimeter
open import Data.Integer.Base using (+_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _≤_; _+_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)
import Data.Rational.Properties as Q

private
  3ℚ 4ℚ 5ℚ : ℚ
  3ℚ = (+ 3) / 1
  4ℚ = (+ 4) / 1
  5ℚ = (+ 5) / 1

l3 : IsLength (3ℚ , 0ℚ) 3ℚ
l3 = record { nonneg = toWitness {a? = 0ℚ Q.≤? 3ℚ} tt ; square = refl }
l4 : IsLength (0ℚ , 4ℚ) 4ℚ
l4 = record { nonneg = toWitness {a? = 0ℚ Q.≤? 4ℚ} tt ; square = refl }
l5 : IsLength (3ℚ , 4ℚ) 5ℚ
l5 = record { nonneg = toWitness {a? = 0ℚ Q.≤? 5ℚ} tt ; square = refl }

run : PerLens ℚ-group ℚLengths ((3ℚ , 0ℚ) ∷ (0ℚ , 4ℚ) ∷ []) (3ℚ + (4ℚ + 0ℚ)) 5ℚ
run = cons l3 (cons l4 nil l4′) l5
  where
  l4′ : IsLength (0ℚ + 0ℚ , 4ℚ + 0ℚ) 4ℚ
  l4′ = record { nonneg = toWitness {a? = 0ℚ Q.≤? 4ℚ} tt ; square = refl }

chord-shorter : 5ℚ ≤ (3ℚ + (4ℚ + 0ℚ))
chord-shorter = perlens-triangle ℚ-group ℚLengths run
