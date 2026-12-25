{-# OPTIONS --safe --without-K #-}
-- U·V = [[1,1],[1,1]] has rank 1; with G = I and t = 1, M = U·V + 2·I = [[3,1],[1,3]] has det 8,
-- divisible by 2^(t(s−R)) = 2.
module DeterminantDivisibilityExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; I)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Arithmetic.DiagonalNecessity using (pw)
open import Matrix.DeterminantDivisibility

U : Matrix 2 1
U _ _ = + 1

V : Matrix 1 2
V _ _ = + 1

det-is-8 : det (Perturbed 1 U V I) ≡ + 8
det-is-8 = refl

divisible : pw 2 1 ∣ det (Perturbed 1 U V I)
divisible = det-divisible {R = 1} 1 U V I
