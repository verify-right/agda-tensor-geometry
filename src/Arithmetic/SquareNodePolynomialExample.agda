{-# OPTIONS --safe --without-K #-}
-- Two labels, five rational nodes, unit matrix entries. At degree six
-- the two matching output pairs survive. Degree five vanishes.
module Arithmetic.SquareNodePolynomialExample where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base using (0ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Arithmetic.SquareFilterPairExample using (nodes; sep; centre)
open import Arithmetic.SquareFilterInterchangeExample using (one)
open import Arithmetic.SquareNodePolynomial +-*-commutativeRing

open Expanded nodes sep 1 centre refl (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))) one
  1 0 0 1 0 0 (s≤s z≤n) z≤n z≤n (s≤s z≤n) z≤n z≤n

hit : coeff expanded 6 ≡ 1ℚ
hit = proj₂ leading

below : coeff expanded 5 ≡ 0ℚ
below = proj₁ leading 5 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
