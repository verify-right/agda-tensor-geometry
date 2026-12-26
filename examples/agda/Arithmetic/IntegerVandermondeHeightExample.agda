{-# OPTIONS --safe --without-K #-}
-- Regression values for `Arithmetic.IntegerVandermondeHeight`, by `refl`.
-- Scalars 0 and 1 (d = 2, m = 1): the rows (1,0), (1,1) have determinant 1.
module Arithmetic.IntegerVandermondeHeightExample where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Integer.Base using (+_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Integer.Properties as ℤP
open import Matrix.Determinant ℤP.+-*-commutativeRing using (det)
open import Arithmetic.ColumnFlushRat using (σ)
open import Arithmetic.IntegerVandermondeHeight using (vandermonde)

det-2 : det (vandermonde 2 (λ r → σ 1 r)) ≡ + 1
det-2 = refl
