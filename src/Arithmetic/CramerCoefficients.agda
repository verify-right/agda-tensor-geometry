{-# OPTIONS --safe --without-K #-}
-- Cramer coefficients over ℤ.
--
-- For a square integer matrix X (k × k) and a column y, the integers a_b = Σ_l adj(X)_{b l} y_l
-- satisfy (det X)·y_i = Σ_b X_{i b} · a_b for all rows i (`cramer-coefficients`).
-- Proof: X·(adj X·Y) = (X·adj X)·Y = (det X · I)·Y, where Y is y as a k × 1 matrix.
-- Use: with X = A_{I,C} on the kept columns C and Δ = det X ≠ 0, a column y of A that is
-- dependent on C satisfies the span identity of `Arithmetic.PrefixThreshold` on the rows I.
module Arithmetic.CramerCoefficients where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base as Fin using (Fin) renaming (zero to fz)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
  using (Matrix; _·_; ·-assoc; ·-cong; sum)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.Adjugate ZP.+-*-commutativeRing using (adj)
open import Arithmetic.WeightedBasis using (X·adj)
open import Arithmetic.RankDeficientDeterminant using (scaleI; ΔM; sum≡wsum)
open import Arithmetic.PrefixValuationBound using (wsum)

cramer-coefficients : ∀ {k} (X : Matrix k k) (y : Fin k → ℤ) i →
  det X ℤ.* y i ≡ wsum (λ b → X i b ℤ.* sum (λ l → adj X b l ℤ.* y l))
cramer-coefficients {k} X y i =
  trans (sym (ΔM (det X) Y i fz))
    (trans (·-cong {A = scaleI (det X)} {A′ = X · adj X} {B = Y} {B′ = Y} (λ a b → sym (X·adj X a b)) (λ a b → refl) i fz)
      (trans (·-assoc X (adj X) Y i fz) (sum≡wsum (λ b → X i b ℤ.* sum (λ l → adj X b l ℤ.* y l)))))
  where
    Y : Matrix k 1
    Y l _ = y l
