{-# OPTIONS --safe --without-K #-}
-- n = 0, one node. The degree-0 coefficient of the packed a-leg at the only
-- decoded vertex is 1, and the degree-0 coefficient of the packed centre
-- column is 1.
module Arithmetic.SquarePolynomialMapsExample where

open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.List.Base using (List; _∷_; [])
open import Data.Fin.Base using (Fin; zero; combine)
open import Data.List.Relation.Unary.All using ([])
open import Data.Product.Base using (_×_)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Sep; sep-nil; sep-cons)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open import Arithmetic.SquarePolynomialMaps +-*-commutativeRing

-- One node. The centre row is 0, and 4 · 0 < 1.
as : List ℚ
as = 1ℚ ∷ []

sep : Sep as
sep = sep-cons [] sep-nil

-- The reciprocal square is 1 at every label, including the single Fin 1 pair.
one : Weight (ℕ × ℕ)
one = record
  { entry     = λ _ → 1ℚ
  ; inverse   = λ _ → 1ℚ
  ; *-inverse = λ _ → refl
  }

open At as sep 0 zero refl (s≤s z≤n) one

z : Fin 1
z = zero

-- Decoded vertex (0, 0) on leg a. The constant term is 1.
vertex : coeff (aᴹ (combine z z) (combine z z)) 0 ≡ 1ℚ
vertex = refl

-- Decoded centre column at the only node pair. The constant term is 1.
centre : coeff (Oᴹ z (combine z z)) 0 ≡ 1ℚ
centre = refl
