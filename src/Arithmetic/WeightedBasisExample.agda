{-# OPTIONS --safe --without-K #-}
-- Weighted determinant basis, p = 2, n = 2.
-- Basis X = {x+y (weight 2), x+3y (weight 1)}: det X = 2, v = 1, score = 3 − 1 = 2.
-- Competitor C = {x+y (weight 2), x (weight 0)}: det C = −1, v = 0, score = 2.
-- The four one-row exchanges X → rows of C pass the certificate, so C cannot beat X, and the scores tie.
module Arithmetic.WeightedBasisExample where

open import Data.Nat.Base as ℕ using (ℕ; _≤_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Integer.Divisibility.Signed using (divides; _∣?_)
open import Relation.Nullary.Decidable using (from-no)
open import Data.Nat.Primality using (prime[2])
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Nat.Base using (s≤s; z≤n)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ZP
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Arithmetic.DeterminantBudget using (sumN)
open import Arithmetic.WeightedBasis using (replace)
open import Arithmetic.WeightedBasis using (Exchange)
open import Arithmetic.WeightedBasisOptimal using (exchange-optimal)

X C : Matrix 2 2
X fz fz = + 1
X fz (fs fz) = + 1
X (fs fz) fz = + 1
X (fs fz) (fs fz) = + 3
C fz fz = + 1
C fz (fs fz) = + 1
C (fs fz) fz = + 1
C (fs fz) (fs fz) = + 0

HX HC : Fin 2 → ℕ
HX fz = 2
HX (fs fz) = 1
HC fz = 2
HC (fs fz) = 0

cert : Exchange 2 X C HX HC 1
cert fz fz = inj₂ (divides (+ 1) refl)
cert fz (fs fz) = inj₁ refl
cert (fs fz) fz = inj₂ (divides (+ 6) refl)
cert (fs fz) (fs fz) = inj₂ (divides (-[1+ 0 ]) refl)

-- det X = 2¹·1, det C = 2⁰·(−1): the scores satisfy 2 + 1 ≤ 3 + 0.
score≤ : sumN HC ℕ.+ 1 ≤ sumN HX ℕ.+ 0
score≤ = exchange-optimal prime[2] X C HX HC 1 (+ 1) 0 (-[1+ 0 ]) refl (from-no ((+ 2) ∣? (+ 1))) refl (from-no ((+ 2) ∣? -[1+ 0 ])) cert
