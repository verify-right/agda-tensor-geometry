{-# OPTIONS --safe --without-K #-}
-- n = 0. The supplied matrix is the constant 2 of
-- SquareRationalInputsExample. The cutoff 6·0² is 0, so the leading
-- coefficient is the degree-0 coefficient. At the single output index
-- that coefficient equals the paired-target entry, and the matched
-- entry is 1ℚ.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8,
-- pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
module Arithmetic.SquareRationalLeadExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Rational.Base using (1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; trans)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open CommutativeRing +-*-commutativeRing using (semiring)
open import Arithmetic.SquarePairedTarget semiring using (one)
open import Arithmetic.SquareRationalInputsExample using (C; nz)
import Arithmetic.SquareRationalLead as Transfer

module Y = Transfer.At 0 C nz

ix : Fin 1 × Fin 1 × Fin 1 × Fin 1 × Fin 1 × ⊤
ix = zero , zero , zero , zero , zero , tt

-- Transported leading coefficient, then the single matched output entry.
degree-zero : coeff (Y.action ix) 0 ≡ 1ℚ
degree-zero = trans (proj₂ (Y.leading ix)) (one {q = 1} zero zero zero zero zero)
