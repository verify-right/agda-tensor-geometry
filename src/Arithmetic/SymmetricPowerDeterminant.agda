{-# OPTIONS --safe --without-K #-}
-- det Symⁿ A = (det A)^E(n) over ℤ, E(n) = 0 + 1 + … + n = n(n+1)/2: the case R = ℤ of
-- `Arithmetic.SymmetricPowerDeterminantGeneral.det-sym`, which holds over every commutative ring.
-- `mk a b c d` is the matrix [a b; c d].
module Arithmetic.SymmetricPowerDeterminant where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using () renaming (zero to fz; suc to fs)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Arithmetic.PolynomialBounds ZP.+-*-commutativeRing using (_^_)
open import Arithmetic.SymmetricPower ZP.+-*-commutativeRing renaming (sym to Sym)
open import Arithmetic.SymmetricPowerTriangular ZP.+-*-commutativeRing using (E)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
import Arithmetic.SymmetricPowerDeterminantGeneral ZP.+-*-commutativeRing as General

mk : ℤ → ℤ → ℤ → ℤ → Matrix 2 2
mk a b c d fz fz = a
mk a b c d fz (fs fz) = b
mk a b c d (fs fz) fz = c
mk a b c d (fs fz) (fs fz) = d

det-sym : ∀ n (A : Matrix 2 2) → det (Sym n A) ≡ det A ^ E n
det-sym = General.det-sym
