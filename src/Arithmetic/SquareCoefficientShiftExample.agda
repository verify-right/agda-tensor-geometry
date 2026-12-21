{-# OPTIONS --safe --without-K #-}
-- n = 0, so the cutoff is 0 and the residual is the polynomial itself.
-- On Fin 1 both paired wires are 1, and the constant polynomial +1 has that
-- constant term. Its coefficients from degree 1 on are zero, which is
-- Lt (suc 0).
module Arithmetic.SquareCoefficientShiftExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; combine)
open import Data.Nat.Base using (ℕ; suc; _≤_; s≤s; z≤n)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (module CommutativeRing)
open CommutativeRing +-*-commutativeRing using (semiring; _*_)
open import Matrix.Base semiring using (I)
open import Polynomial.ListRing +-*-commutativeRing using (Poly; coeff)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Lt)
open import Arithmetic.SquareResidual +-*-commutativeRing using (Below)
open import Arithmetic.SquareCoefficientShift +-*-commutativeRing

p : Poly
p = + 1 ∷ []

low : Below 0 p
low i ()

high : Lt 1 p
high (suc i) le = refl

match : coeff p 0 ≡ + 1
match = refl

open import Arithmetic.SquareResidual +-*-commutativeRing using (residual)
open import Arithmetic.PolynomialShift +-*-commutativeRing using (ev0)

constant : ev0 (residual 0 p) ≡ + 1
constant = shifted-constant 0 p (+ 1) match

degree : Lt 1 (residual 0 p)
degree = shifted-degree 0 0 p high

z : Fin 1
z = zero {0}

wireˡ : I (combine z z) (combine z z) ≡ + 1
wireˡ = refl

wireʳ : (I z z * I z z) * (I z z * I z z) ≡ + 1
wireʳ = refl

factored : ev0 (residual 0 p) ≡ (I z z * I z z) * (I z z * I z z)
factored = constant-wires 0 p z z z z z z z z match
