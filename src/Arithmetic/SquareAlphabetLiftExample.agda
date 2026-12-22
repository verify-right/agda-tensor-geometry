{-# OPTIONS --safe --without-K #-}
-- Padding of `Arithmetic.SquareAlphabetLift` over ℚ with a 2 × 2 matrix and its entrywise inverse.
-- The padded weight agrees with the matrix inside the corner and is 1 outside.
-- The full lift needs a separated alphabet of length 4q − 3 for every q (a field of the
-- module); this example tests only the padding.
module Arithmetic.SquareAlphabetLiftExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; z≤n; s≤s) renaming (_≤_ to _≤ⁿ_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; +-mono-≤; +-0-commutativeMonoid)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_; _+_; _/_)
open import Data.Rational.Properties using (+-*-commutativeRing; 1≢0)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareWeights +-*-commutativeRing using (entry; inverse)
open import Arithmetic.SquareAlphabetLift +-0-commutativeMonoid _≤ⁿ_
  ≤-reflexive ≤-trans +-mono-≤ +-*-commutativeRing 1≢0
  using (padWeight)

-- A has all entries 2; its entrywise inverse B has all entries 1/2.
A B : Fin 2 → Fin 2 → ℚ
A _ _ = 1ℚ + 1ℚ
B _ _ = + 1 / 2

inv : ∀ i j → A i j * B i j ≡ 1ℚ
inv _ _ = refl

-- Inside the 2 × 2 corner the weight equals the matrix and its inverse.
inside : entry (padWeight A B inv) (1 , 0) ≡ 1ℚ + 1ℚ
inside = refl

inside⁻¹ : inverse (padWeight A B inv) (0 , 1) ≡ + 1 / 2
inside⁻¹ = refl

-- Outside the corner both are 1.
outside : entry (padWeight A B inv) (2 , 0) ≡ 1ℚ
outside = refl

outside⁻¹ : inverse (padWeight A B inv) (0 , 5) ≡ 1ℚ
outside⁻¹ = refl
