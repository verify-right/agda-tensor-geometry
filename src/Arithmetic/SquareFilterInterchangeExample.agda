{-# OPTIONS --safe --without-K #-}
-- Alphabet of five nodes, n = 1, constant weight 1. The node-outside sum at
-- degree 6 is 1 on the equal diagonal and 0 one degree below.
module Arithmetic.SquareFilterInterchangeExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (_×_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing; *-identityˡ)
open import Arithmetic.SquareFilterPairExample using (nodes; sep; centre)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open import Arithmetic.SquareFilterInterchange

one : Weight (ℕ × ℕ)
one = record { entry = λ _ → 1ℚ ; inverse = λ _ → 1ℚ ; *-inverse = λ _ → *-identityˡ 1ℚ }

open Interchange +-*-commutativeRing
open At nodes sep 1 centre refl (from-yes (5 ≤? 5)) one
  1 0 0 1 0 0
  (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1))
  (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1))

leading : outside 6 ≡ 1ℚ
leading = refl

below : outside 5 ≡ 0ℚ
below = refl
