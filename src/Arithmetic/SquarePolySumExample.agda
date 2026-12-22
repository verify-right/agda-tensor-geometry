{-# OPTIONS --safe --without-K #-}
-- The constant polynomial 1 times a one-term sum of an empty sum has constant term 0.
module Arithmetic.SquarePolySumExample where

open import Data.Integer.Base using (+_)
open import Data.List.Base using ([] ; _∷_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.ListRing +-*-commutativeRing using (Poly; coeff; _*ₚ_; _≈ₚ_)
open _≈ₚ_
open import Arithmetic.CoefficientSum +-*-commutativeRing using (psum)
open import Arithmetic.SquarePolySum +-*-commutativeRing using (psum-mul₂)

V : Poly
V = + 1 ∷ []

empty-inner : coeff (V *ₚ psum {1} (λ _ → psum {ℕ.zero} (λ ()))) 0 ≡ + 0
empty-inner = at (psum-mul₂ {1} {ℕ.zero} V (λ _ ())) 0
