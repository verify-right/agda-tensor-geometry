{-# OPTIONS --safe --without-K #-}
-- The greedy sequence exists up to the size of any nonzero minor.
--
-- If A has a nonzero r-minor (rows I₀, columns J₀), then `GreedySequence.Chain`'s hypothesis `exist` holds for
-- all k < r: a nonzero r-minor contains a nonzero (k+1)-minor (`MinorDescent.rank-prefix`), and a nonzero
-- k-minor on the kept columns extends by a column (`BasisExtension.basis-extension`). Hence
-- `greedy-threshold`: with c_0, …, c_{r-1} the greedy columns, every k+1 columns with a nonzero (k+1)-minor
-- include one of score at most x(c_k), for each k < r. No hypothesis on the stages remains.
module Arithmetic.GreedyExistence where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Data.Product.Base using (_,_; ∃)
open import Arithmetic.BasisExtension using (basis-extension)
open import Arithmetic.MinorDescent using (rank-prefix)
import Arithmetic.GreedyColumnChoice
open import Arithmetic.GreedySequence using (State; module Chain)
open State

module _ {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (r : ℕ) (d : Fin n)
  (I₀ : Fin r → Fin m) (J₀ : Fin r → Fin n) (nz₀ : det (λ a b → A (I₀ a) (J₀ b)) ≢ + 0) where

  exist : ∀ k → suc k ℕ.≤ r → ∀ (s : State A x k) →
    ∃ λ j → ∃ λ I′ → Arithmetic.GreedyColumnChoice.Good A x k (cols s) j I′
  exist k lt s with rank-prefix A r I₀ J₀ nz₀ k lt
  ... | I′ , J′ , nz′ = basis-extension A x (cols s) (rows s) (nonzero s) I′ J′ nz′

  open Chain A x r d exist public using () renaming (sequence-threshold to greedy-threshold; c to greedy-column)
