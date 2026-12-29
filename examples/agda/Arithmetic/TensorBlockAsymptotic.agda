{-# OPTIONS --safe --without-K #-}
-- The block certificate on order-3 tensors is an asymptotic comparison.
--
-- Arithmetic.TensorStrassenRegression builds
--   Cat (P ^ N) (L · y)
-- by Arithmetic.PolynomialBlockAssembly.polynomial-block-rules at P = κ = ⟨2⟩,
-- coefficient β = 1, exponent v = (1), N = 1 and an empty rule list, over the
-- restriction preorder of Arithmetic.TensorStrassen.
-- Algebra.CatalyticAsymptotic.block-asymptotic is that certificate read as
--   AsymptoticLe (L · y) (P ^ N)
-- (Strassen 1988, "The asymptotic spectrum of tensors", §2,
-- https://doi.org/10.1515/crll.1988.384.102).  The arguments are the ones
-- already checked for result.  The block count L stays on the left.
module Arithmetic.TensorBlockAsymptotic where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.CatalyticAsymptotic using (block-asymptotic)
open import Data.List.Relation.Unary.All using ([] ; _∷_)
open import Data.Nat.Base using (z≤n ; s≤s)
open import Data.Product.Base using (_,_)
import Arithmetic.TensorStrassenRegression as TSR
open import Arithmetic.TensorStrassen TSR.R TSR.nontrivial
  using (tensorStrassenPreorder ; zero-least)
open import Arithmetic.TensorRestrictionSemiring (CommutativeRing.commutativeSemiring TSR.R) 3
  using (tensorSemiring)

asymptotic =
  block-asymptotic tensorSemiring tensorStrassenPreorder zero-least
    TSR.X TSR.nzX TSR.rules (λ ())
    TSR.ps (s≤s z≤n ∷ []) 1 (s≤s z≤n) TSR.v 1
    ((TSR.cert , TSR.ineq) ∷ [])
