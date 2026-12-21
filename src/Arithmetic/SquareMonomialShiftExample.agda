{-# OPTIONS --safe --without-K #-}
module Arithmetic.SquareMonomialShiftExample where

open import Data.Nat.Base using (zero; suc; _<_; _≤_; s≤s; z≤n)
open import Data.Integer.Base using (+_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using ([] ; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.ListRing +-*-commutativeRing using (Poly; coeff; _*ₚ_)
open import Arithmetic.SquareCentrePolynomial +-*-commutativeRing using (monomial)
open import Arithmetic.SquareMonomialShift +-*-commutativeRing

-- (3ε) · (2 + 5ε). Degree 0 vanishes. Degrees 1 and 2 are 3 · 2 and 3 · 5.
p : Poly
p = + 2 ∷ + 5 ∷ []

low : coeff (monomial (+ 3) 1 *ₚ p) 0 ≡ + 0
low = below (+ 3) 1 p 0 (s≤s z≤n)

deg1 : coeff (monomial (+ 3) 1 *ₚ p) 1 ≡ + 3 * + 2
deg1 = carry (+ 3) 1 p 1 (s≤s z≤n)

deg2 : coeff (monomial (+ 3) 1 *ₚ p) 2 ≡ + 3 * + 5
deg2 = carry (+ 3) 1 p 2 (s≤s z≤n)

-- Both diagonal monomials, at n = 1 and centre index 0, acting on p.
module Both =
  Diagonals 1 0 0 0 0 1 0 0 0 (+ 1) (+ 1) (+ 1) p

left-ok = Both.left-carry
right-ok = Both.right-carry
