{-# OPTIONS --safe --without-K #-}
module Arithmetic.LeadingProductExample where

open import Data.Nat.Base using (zero; suc; _+_; s≤s; z≤n)
open import Data.Integer.Base using (+_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using ([] ; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (Poly; coeff; _*ₚ_)
open import Arithmetic.SquareResidual +-*-commutativeRing using (Below)
open import Arithmetic.LeadingProduct +-*-commutativeRing

-- 2X vanishes below degree 1. 3X² vanishes below degree 2.
p : Poly
p = + 0 ∷ + 2 ∷ []

q : Poly
q = + 0 ∷ + 0 ∷ + 3 ∷ []

p-low : Below 1 p
p-low zero _ = refl
p-low (suc _) (s≤s ())

q-low : Below 2 q
q-low zero _ = refl
q-low (suc zero) _ = refl
q-low (suc (suc _)) (s≤s (s≤s ()))

-- The product vanishes at degree 2 and its degree-3 coefficient is 2 · 3.
vanish : coeff (p *ₚ q) 2 ≡ + 0
vanish = below p q 1 2 p-low q-low 2 (s≤s (s≤s (s≤s z≤n)))

lead : coeff (p *ₚ q) (1 + 2) ≡ + 2 * + 3
lead = leading p q 1 2 p-low q-low

-- A bound of zero asks for nothing. The constant term is the product of
-- the constant terms.
u : Poly
u = + 4 ∷ []

v : Poly
v = + 5 ∷ []

constant : coeff (u *ₚ v) 0 ≡ + 4 * + 5
constant = leading u v 0 0 (λ _ ()) (λ _ ())

-- The zero polynomial vanishes below degree 1, and so does its product with X.
z : Poly
z = + 0 ∷ []

x : Poly
x = + 0 ∷ + 1 ∷ []

z-low : Below 1 z
z-low zero _ = refl
z-low (suc _) (s≤s ())

x-low : Below 1 x
x-low zero _ = refl
x-low (suc _) (s≤s ())

gone : coeff (z *ₚ x) (1 + 1) ≡ + 0 * + 1
gone = leading z x 1 1 z-low x-low
