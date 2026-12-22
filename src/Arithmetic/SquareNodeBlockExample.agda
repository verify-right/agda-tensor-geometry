{-# OPTIONS --safe --without-K #-}
-- n = 0, one node, every label 0. The degree-0 coefficient of the paired
-- product times the centre polynomial equals the degree-0 coefficient of
-- the node sum, and that coefficient is 1.
module Arithmetic.SquareNodeBlockExample where

open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Rational.Base using (1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff; _*ₚ_; _≈ₚ_)
open _≈ₚ_ using (at)
open import Arithmetic.SquareCentreMap +-*-commutativeRing using (restrict)
open import Arithmetic.SquareCentrePolynomial +-*-commutativeRing
  using (module Centre)
open import Arithmetic.SquareTermProductExample using (as; sep; one)
open import Arithmetic.SquareNodeBlock +-*-commutativeRing

open At as sep 0 zero refl (s≤s z≤n) one zero zero zero zero zero zero

z : Fin 1
z = zero

-- The single node sum has constant term 1.
nodes : coeff (at-nodes z z) 0 ≡ 1ℚ
nodes = refl

-- block carries that coefficient to the paired product.
degree-0 :
  coeff (paired z z *ₚ Centre.centrePoly (restrict {q} one) (node z) (node z)) 0
    ≡ 1ℚ
degree-0 = trans (at (block z z) 0) nodes
