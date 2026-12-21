{-# OPTIONS --safe --without-K #-}
-- Executable example of `Arithmetic.SquareResidual` over ℤ with h = 2, D = 1:
-- p = 5X² + 7X³ = X² · (5 + 7X), residual 5 ∷ 7 ∷ [].
module Arithmetic.SquareResidualExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (zero; suc; s≤s; _+_)
open import Data.List.Base using (List; []; _∷_; _++_; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff; _≈ₚ_)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Lt)
open import Arithmetic.PolynomialShift +-*-commutativeRing using (ev0)
open import Arithmetic.SquareResidual +-*-commutativeRing

p : List ℤ
p = + 0 ∷ + 0 ∷ + 5 ∷ + 7 ∷ []

constant-term : ev0 (residual 2 p) ≡ + 5
constant-term = refl

coeff-1 : coeff (residual 2 p) 1 ≡ + 7
coeff-1 = refl

coeff-2 : coeff (residual 2 p) 2 ≡ + 0
coeff-2 = refl

low : Below 2 p
low zero          _                   = refl
low (suc zero)    _                   = refl
low (suc (suc i)) (s≤s (s≤s ()))

high : Lt (2 + 2) p
high (suc (suc (suc (suc i)))) _ = refl
high zero                      ()
high (suc zero)                (s≤s ())
high (suc (suc zero))          (s≤s (s≤s ()))
high (suc (suc (suc zero)))    (s≤s (s≤s (s≤s ())))

shifted : p ≈ₚ replicate 2 (+ 0) ++ residual 2 p
shifted = residual-shift 2 p low

degree : Lt 2 (residual 2 p)
degree = residual-degree 2 1 p high
