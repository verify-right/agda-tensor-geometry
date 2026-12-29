{-# OPTIONS --safe --without-K #-}
-- Threshold property of a greedy column sequence.
--
-- Setting: an integer matrix A (m × n), column scores x, kept columns c_0, c_1, … . Suppose for each k
-- there is Δ_k ≠ 0 such that every column j with x_j > x(c_k) satisfies
--     Δ_k · A_{i j} = Σ_{b<k} A_{i, c_b} · a_{k,j,b}          (all rows i),
-- that is, Δ_k times each high-score column lies in the integer span of the first k kept columns.
-- Then every (k+1)-column selection J with a nonzero (k+1)-minor has a column of score at most x(c_k)
-- (`threshold`). This is the `thr` hypothesis of `Arithmetic.PrefixMatrixBound.Greedy`.
-- Proof: otherwise all k+1 selected columns have score above x(c_k), so Δ_k · A_{I,J} = U · C with U
-- the (k+1) × k matrix of kept columns, and `span-det-zero` gives det A_{I,J} = 0.
module Arithmetic.PrefixThreshold where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?)
open import Data.Integer.Base as ℤ using (ℤ; +_; _≤_; _<_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; ∃; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Nullary.Negation using (¬∃⇒∀¬)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.RankDeficientDeterminant using (span-det-zero)

-- One stage k of the argument: the span identity is only needed for this k.
module _ {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (c : ℕ → Fin n) (k : ℕ) (Δk : ℤ)
  (coefk : Fin n → Fin k → ℤ) where

  threshold-at : Δk ≢ + 0 →
    (∀ j → x (c k) < x j → ∀ i → Δk ℤ.* A i j ≡ wsum (λ b → A i (c (toℕ b)) ℤ.* coefk j b)) →
    ∀ (I : Fin (suc k) → Fin m) (J : Fin (suc k) → Fin n) →
    det (λ a b → A (I a) (J b)) ≢ + 0 → ∃ λ q → x (J q) ≤ x (c k)
  threshold-at nz sp I J nzdet with any? (λ q → x (J q) ZP.≤? x (c k))
  ... | yes ex = ex
  ... | no ¬ex = ⊥-elim (nzdet (span-det-zero (λ a q → A (I a) (J q)) (λ a b → A (I a) (c (toℕ b)))
                    (λ b q → coefk (J q) b) Δk nz (λ a q → sp (J q) (ZP.≰⇒> (¬∃⇒∀¬ ¬ex q)) (I a))))

module _ {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (c : ℕ → Fin n) (Δ : ℕ → ℤ)
  (coef : ∀ k → Fin n → Fin k → ℤ) where

  Span : ℕ → Set
  Span k = ∀ j → x (c k) < x j → ∀ i → Δ k ℤ.* A i j ≡ wsum (λ b → A i (c (toℕ b)) ℤ.* coef k j b)

  threshold : ∀ k → Δ k ≢ + 0 → Span k → ∀ (I : Fin (suc k) → Fin m) (J : Fin (suc k) → Fin n) →
    det (λ a b → A (I a) (J b)) ≢ + 0 → ∃ λ q → x (J q) ≤ x (c k)
  threshold k nz sp = threshold-at A x c k (Δ k) (coef k) nz sp
