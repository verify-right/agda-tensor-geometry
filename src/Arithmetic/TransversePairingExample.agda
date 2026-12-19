{-# OPTIONS --safe --without-K #-}
-- ν = (1,−1) ≼ μ = (2,−2) and z = (1,−1): tr μ z = −4 ≤ −2 = tr ν z.
module Arithmetic.TransversePairingExample where

open import Data.List.Base using (_∷_; [])
open import Data.Integer.Base using (+_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.TransversePairing using (tr)

μ ν z : _
μ = + 2 ∷ - (+ 2) ∷ []
ν = + 1 ∷ - (+ 1) ∷ []
z = + 1 ∷ - (+ 1) ∷ []

trμ : tr μ z ≡ - (+ 4)
trμ = refl

trν : tr ν z ≡ - (+ 2)
trν = refl
