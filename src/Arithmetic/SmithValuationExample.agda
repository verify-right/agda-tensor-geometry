{-# OPTIONS --safe --without-K #-}
-- W = [[2,4,4],[-6,6,12],[10,-4,-16]] (Wikipedia, "Smith normal form") has Smith diagonal (2, 6, 12), computed
-- by `Integer.Smith.smith`, not supplied. With p = 2 the valuations are (1, 1, 2), so v₂(det W) = 4
-- (det W = ±144 = ±2⁴·9).
module Arithmetic.SmithValuationExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Integer.Examples using (W)
open import Arithmetic.SmithDeterminant using (diag)

pp : Prime 2
pp = from-yes (prime? 2)

open import Arithmetic.SmithValuation 0 pp using (valuation-det)
open import NumberTheory.Valuation 0 using (exponent; factorize)

diag-W : (diag W zero ≡ + 2) × (diag W (suc zero) ≡ + 6) × (diag W (suc (suc zero)) ≡ + 12)
diag-W = refl , refl , refl

nz : det W ≢ + 0
nz ()


-- v₂ of the Smith entries, from the computed diagonal.
valuations : (exponent (factorize ℤ.∣ diag W zero ∣) ≡ 1) × (exponent (factorize ℤ.∣ diag W (suc zero) ∣) ≡ 1)
             × (exponent (factorize ℤ.∣ diag W (suc (suc zero)) ∣) ≡ 2)
valuations = refl , refl , refl

-- |det W| computed by the determinant expansion.
abs-det-W : ℤ.∣ det W ∣ ≡ 144
abs-det-W = refl

-- 1 + 1 + 2 = v₂(144) = 4, matching `valuation-det`.
v₂-144 : exponent (factorize 144) ≡ 4
v₂-144 = refl
