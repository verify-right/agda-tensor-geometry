{-# OPTIONS --safe --without-K #-}
-- n = 0 over ℚ, one node. The matched a and a′ entries are the constant
-- polynomials 1 and 1. A two-letter primary mismatch is the zero polynomial.
module Arithmetic.SquareVertexMapsExample where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.List.Base using (List; _∷_; [])
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.List.Relation.Unary.All using ([])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Sep; sep-nil; sep-cons)
open import Arithmetic.SquareVertexMaps +-*-commutativeRing

-- One node. The centre row is 0, and 4·0 < 1.
as : List ℚ
as = 1ℚ ∷ []

sep : Sep as
sep = sep-cons [] sep-nil

module Hit = Maps as sep 0 zero refl (s≤s z≤n)

z : Fin 1
z = zero

-- Degree 0. The a-coefficient is the node weight, and the a′-coefficient is 1.
a-hit : coeff (Hit.A (combine z z) (combine z z)) 0 ≡ 1ℚ
a-hit = refl

a′-hit : coeff (Hit.A′ (combine z z) (combine z z)) 0 ≡ 1ℚ
a′-hit = refl

-- The second diagonal is the same matrix.
b-hit : coeff (Hit.B (combine z z) (combine z z)) 0 ≡ 1ℚ
b-hit = refl

-- Above the degree the coefficient is zero.
a-above : coeff (Hit.A (combine z z) (combine z z)) 1 ≡ 0ℚ
a-above = refl

-- Two letters. The primary labels 0 and 1 disagree.
import Arithmetic.SquareFilterPairExample as Pair

module Miss = Maps Pair.nodes Pair.sep 1 Pair.centre refl
  (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))

h0 h1 : Fin Miss.q
h0 = zero
h1 = suc zero

v0 : Fin Miss.q
v0 = zero

i0 : Fin Miss.L
i0 = zero

-- Primary labels 0 and 1. The constant term of each leg is zero.
miss : coeff (Miss.A (combine h0 v0) (combine h1 i0)) 0 ≡ 0ℚ
miss = refl

miss′ : coeff (Miss.A′ (combine h1 v0) (combine h0 i0)) 0 ≡ 0ℚ
miss′ = refl
