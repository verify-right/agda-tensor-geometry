{-# OPTIONS --safe --without-K #-}
-- Span identity for a column dependent on k kept columns.
--
-- Let A be an integer matrix, I a selection of k rows and C a selection of k columns with
-- Δ = det A_{I,C} ≠ 0, and j a column. Suppose every bordered (k+1)-minor
--     [ A_{i j}   A_{i,C} ]
--     [ A_{I,j}   A_{I,C} ]       (i any row)
-- vanishes. Then with the Cramer coefficients a_b = Σ_l adj(A_{I,C})_{b l} A_{I_l, j},
--     Δ · A_{i j} = Σ_b A_{i, C_b} · a_b     for every row i        (`span-identity`).
-- Proof: `det-bordered` gives 0 = Δ·A_{i j} − Σ_b A_{i,C_b} a_b. The coefficients a_b do not depend on i,
-- so one table serves all rows; this is the `Span` hypothesis of `Arithmetic.PrefixThreshold`.
module Arithmetic.GreedySpan where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base as Fin using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; sum)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.Adjugate ZP.+-*-commutativeRing using (adj)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.BorderedMinor using (a; r; bordered; det-bordered)

module _ {m n k : ℕ} (A : Matrix m n) (I : Fin k → Fin m) (C : Fin k → Fin n) (j : Fin n) where

  private
    X : Matrix k k
    X p q = A (I p) (C q)

    y : Fin k → ℤ
    y p = A (I p) j

  coefficient : Fin k → ℤ
  coefficient = a X (λ _ → + 0) y (+ 0)

  span-identity : det X ≢ + 0 →
    (∀ i → det (bordered X (λ b → A i (C b)) y (A i j)) ≡ + 0) →
    ∀ i → det X ℤ.* A i j ≡ wsum (λ b → A i (C b) ℤ.* coefficient b)
  span-identity nz van i = ZP.m-n≡0⇒m≡n (det X ℤ.* A i j) _ (trans (sym (det-bordered X (λ b → A i (C b)) y (A i j) nz)) (van i))
