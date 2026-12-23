{-# OPTIONS --safe --without-K #-}
-- Cutting the triangle with edges (3,0), (0,4), (−3,−4) along the chord (3,4):
-- A = [(3,0),(0,4)] has length 7, B = [(−3,−4)] has length 5, the chord has
-- length 5, so W(Z⁺) + W(Z⁻) = W(Z) + 5.
module Arithmetic.WidthLawsExample where

open import Arithmetic.EuclidLength using (IsLength)
open import Arithmetic.Halving using (ℚ-distrib)
open import Arithmetic.LengthLaws using (ℚLengths)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.PolygonPerimeter
open import Arithmetic.WidthLaws
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _+_; -_)
open import Relation.Binary.PropositionalEquality using (refl; _≡_)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)
import Data.Rational.Properties as Q

private
  3ℚ 4ℚ 5ℚ 7ℚ : ℚ
  3ℚ = (+ 3) / 1
  4ℚ = (+ 4) / 1
  5ℚ = (+ 5) / 1
  7ℚ = (+ 7) / 1

l3 : IsLength (3ℚ , 0ℚ) 3ℚ
l3 = record { nonneg = toWitness {a? = 0ℚ Q.≤? 3ℚ} tt ; square = refl }
l4 : IsLength (0ℚ , 4ℚ) 4ℚ
l4 = record { nonneg = toWitness {a? = 0ℚ Q.≤? 4ℚ} tt ; square = refl }
l5 : IsLength (3ℚ + 0ℚ , 0ℚ + 4ℚ) 5ℚ
l5 = record { nonneg = toWitness {a? = 0ℚ Q.≤? 5ℚ} tt ; square = refl }
l5′ : IsLength (- 3ℚ , - 4ℚ) 5ℚ
l5′ = record { nonneg = toWitness {a? = 0ℚ Q.≤? 5ℚ} tt ; square = refl }

PA : Per ℚ-group ℚLengths ((3ℚ , 0ℚ) ∷ (0ℚ , 4ℚ) ∷ []) (3ℚ + (4ℚ + 0ℚ))
PA = cons l3 (cons l4 nil)

PB : Per ℚ-group ℚLengths ((- 3ℚ , - 4ℚ) ∷ []) (5ℚ + 0ℚ)
PB = cons l5′ nil

identity : _
identity = cut-identity ℚ-group ℚLengths ℚ-scaling ℚ-distrib PA PB l5
