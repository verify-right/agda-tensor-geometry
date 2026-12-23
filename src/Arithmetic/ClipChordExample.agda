{-# OPTIONS --safe --without-K #-}
-- Edge list (4,0), (0,3), (−4,−3) of the 3-4-5 triangle. Cut the first edge
-- as (1,0) + (3,0) and keep the last edge whole (a′ = e′, b′ = 0). The
-- cut-off run is (3,0), (0,3), (−4,−3) with sum (−1,0). The clipped walk
-- (1,0), (−1,0) has perimeter 2, at most the original perimeter 12.
module Arithmetic.ClipChordExample where

open import Arithmetic.ClipChord
open import Arithmetic.EuclidLength using (IsLength)
open import Arithmetic.LengthLaws using (ℚLengths)
open import Arithmetic.OrderedGroup using (ℚ-group)
open import Arithmetic.PolygonPerimeter
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _≤_; _+_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary.Decidable using (toWitness; True)
open import Data.Unit.Base using (tt)
import Data.Rational.Properties as Q

private
  n m : ℕ → ℚ
  n k = (+ k) / 1
  m k = (-[1+ k ]) / 1   -- −(k+1)

  nn : ∀ a → {w : True (0ℚ Q.≤? a)} → 0ℚ ≤ a
  nn a {w} = toWitness w

l1 : IsLength (n 1 , 0ℚ) (n 1)
l1 = record { nonneg = nn (n 1) {tt} ; square = refl }
l3 : IsLength (n 3 , 0ℚ) (n 3)
l3 = record { nonneg = nn (n 3) {tt} ; square = refl }
l03 : IsLength (0ℚ , n 3) (n 3)
l03 = record { nonneg = nn (n 3) {tt} ; square = refl }
l5 : IsLength (m 3 , m 2) (n 5)
l5 = record { nonneg = nn (n 5) {tt} ; square = refl }
l5′ : IsLength (m 3 + 0ℚ , m 2 + 0ℚ) (n 5)
l5′ = record { nonneg = nn (n 5) {tt} ; square = refl }
l4 : IsLength (n 4 , 0ℚ) (n 4)
l4 = record { nonneg = nn (n 4) {tt} ; square = refl }
l4′ : IsLength (m 3 , 0ℚ) (n 4)
l4′ = record { nonneg = nn (n 4) {tt} ; square = refl }
l1′ : IsLength (m 0 , 0ℚ) (n 1)
l1′ = record { nonneg = nn (n 1) {tt} ; square = refl }
l0 : IsLength (0ℚ , 0ℚ) 0ℚ
l0 = record { nonneg = Q.≤-refl ; square = refl }

run : PerLens ℚ-group ℚLengths ((n 3 , 0ℚ) ∷ (0ℚ , n 3) ∷ (m 3 , m 2) ∷ [])
        (n 3 + (n 3 + (n 5 + 0ℚ))) (n 1)
run = cons l3 (cons l03 (cons l5 nil l5′) l4′) l1′

clipped≤original :
  (0ℚ + (n 1 + (n 1 + (0ℚ + 0ℚ)))) ≤ (0ℚ + (n 4 + ((n 3 + 0ℚ) + (n 5 + 0ℚ))))
clipped≤original = proj₂ (proj₂ (clip-per ℚ-group ℚLengths refl nil (cons l03 nil) nil
  l4 l1 l3 refl l5 l5 l0 refl run))
