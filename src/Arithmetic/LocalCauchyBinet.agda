{-# OPTIONS --safe --without-K #-}
-- Weighted Cauchy–Binet over ℤ_(p).
--
-- `Arithmetic.PairedContent.weighted-cauchy-binet` and `Matrix.CauchyBinet.cauchy-binet` are
-- proved over an arbitrary commutative ring, so they apply to ℤ_(p) (`Arithmetic.LocalInteger`)
-- unchanged:  for A, B : d × k over ℤ_(p) and weights w : Fin k → ℤ_(p),
--     det(A · diag(w) · Bᵗ) = Σ_K (∏_b w_{K_b}) · det A_K · det B_K.
-- This module re-exports the instance; it contains no new proof.  The converse of the local
-- subrank criterion needs, in addition, a statement relating minors of T_w's flattening to
-- p-adic orders (see reports/PT4-blocker.md).
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.LocalInteger using (ℤ₍ₚ₎)
module Arithmetic.LocalCauchyBinet (p : ℕ) (pp : Prime p) where

open import Arithmetic.PairedContent (ℤ₍ₚ₎ p pp) using (weighted; weighted-cauchy-binet) public
open import Matrix.CauchyBinet (ℤ₍ₚ₎ p pp) using (cauchy-binet) public
