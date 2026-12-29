{-# OPTIONS --safe --without-K #-}
-- Greedy column choice implies the threshold property.
--
-- Let A be an integer matrix (m × n), x column scores, c_0, c_1, … kept columns and R_k a selection
-- of k rows. Stage k is *admissible* if
--   * the k × k minor A_{R_k, (c_0…c_{k-1})} is nonzero, and
--   * c_k is a maximal-score witness: every column j with x_j > x(c_k) has all (k+1)-minors on the
--     columns (j, c_0, …, c_{k-1}) equal to zero, for every selection of k+1 rows.
-- (Choosing c_k as a highest-score column that makes some (k+1)-minor with c_0…c_{k-1} nonzero gives
-- this by construction.)
-- Then `Arithmetic.GreedySpan.span-identity` applied to R_k ∪ {i} gives the `Span k` hypothesis of
-- `Arithmetic.PrefixThreshold` with Δ_k = det A_{R_k, c_<k} and Cramer coefficients, and
-- `stage-threshold` concludes: any k+1 columns with a nonzero (k+1)-minor include one of score ≤ x(c_k).
module Arithmetic.GreedyStage where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_; _<_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.BorderedMinor using (bordered)
open import Arithmetic.GreedySpan using (coefficient; span-identity)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.PrefixThreshold using (Span; threshold; threshold-at)

module _ {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (c : ℕ → Fin n) where

  -- columns (j, c_0, …, c_{k-1})
  ext : ∀ {k} → Fin n → Fin (suc k) → Fin n
  ext j fz = j
  ext j (fs b) = c (toℕ b)

  record Stage (k : ℕ) (R : Fin k → Fin m) : Set where
    field
      nonzero : det (λ p q → A (R p) (c (toℕ q))) ≢ + 0
      maximal : ∀ j → x (c k) < x j → ∀ (I′ : Fin (suc k) → Fin m) →
                det (λ a b → A (I′ a) (ext j b)) ≡ + 0

  module _ {k : ℕ} (R : Fin k → Fin m) (st : Stage k R) where
    open Stage st

    stage-span : ∀ j → x (c k) < x j → ∀ i →
      det (λ p q → A (R p) (c (toℕ q))) ℤ.* A i j ≡
      wsum (λ b → A i (c (toℕ b)) ℤ.* coefficient A R (λ b → c (toℕ b)) j b)
    stage-span j hj = span-identity A R (λ b → c (toℕ b)) j nonzero van
      where
        van : ∀ i → det (bordered (λ p q → A (R p) (c (toℕ q))) (λ b → A i (c (toℕ b))) (λ p → A (R p) j) (A i j)) ≡ + 0
        van i = trans (det-cong {M = bordered (λ p q → A (R p) (c (toℕ q))) (λ b → A i (c (toℕ b))) (λ p → A (R p) j) (A i j)}
                        {N = λ a b → A (rows a) (ext j b)} eq) (maximal j hj rows)
          where
            rows : Fin (suc k) → Fin m
            rows fz = i
            rows (fs p) = R p
            eq : ∀ a b → bordered (λ p q → A (R p) (c (toℕ q))) (λ b → A i (c (toℕ b))) (λ p → A (R p) j) (A i j) a b ≡ A (rows a) (ext j b)
            eq fz fz = refl
            eq fz (fs b) = refl
            eq (fs a) fz = refl
            eq (fs a) (fs b) = refl

  -- The threshold property at a single admissible stage.
  stage-threshold : ∀ {k} (R : Fin k → Fin m) (st : Stage k R) (I : Fin (suc k) → Fin m) (J : Fin (suc k) → Fin n) →
    det (λ a b → A (I a) (J b)) ≢ + 0 → ∃ λ q → x (J q) ≤ x (c k)
  stage-threshold {k} R st = threshold-at A x c k (det (λ p q → A (R p) (c (toℕ q))))
    (coefficient A R (λ b → c (toℕ b))) (Stage.nonzero st) (stage-span R st)

  -- A whole admissible sequence: row selections R_k and stages for every k.
  module Sequence (R : ∀ k → Fin k → Fin m) (st : ∀ k → Stage k (R k)) where

    Δseq : ℕ → ℤ
    Δseq k = det (λ p q → A (R k p) (c (toℕ q)))

    coefseq : ∀ k → Fin n → Fin k → ℤ
    coefseq k j = coefficient A (R k) (λ b → c (toℕ b)) j

    span-seq : ∀ k → Span A x c Δseq coefseq k
    span-seq k = stage-span (R k) (st k)

    -- Every k+1 columns with a nonzero (k+1)-minor include one of score at most x(c_k).
    sequence-threshold : ∀ k (I : Fin (suc k) → Fin m) (J : Fin (suc k) → Fin n) →
      det (λ a b → A (I a) (J b)) ≢ + 0 → ∃ λ q → x (J q) ≤ x (c k)
    sequence-threshold k = threshold A x c Δseq coefseq k (Stage.nonzero (st k)) (span-seq k)
