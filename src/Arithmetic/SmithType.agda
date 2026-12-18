{-# OPTIONS --safe --without-K #-}
-- From a Smith normal form to a type: the matrix-to-profile bridge.
--
-- `Integer.Smith` (agda-linear-algebra) puts an integer matrix in Smith form D = diag(d₁, …, d_r, 0, …)
-- with dᵢ ∣ dᵢ₊₁. A presentation matrix in that form presents the finite module ⊕ᵢ ℤ/dᵢ, so the dᵢ are
-- its invariant factors and the type of the module is the list of their valuations at a chosen prime.
-- This module extracts that data from the Smith derivation:
--   `factors`        the list d₁, …, d_r of positive invariant factors;
--   `factors-chain`  consecutive divisibility dᵢ ∣ dᵢ₊₁, the defining property of invariant factors;
--   `factors-pos`    each factor is positive, so a valuation of it is a natural number;
--   `type`           the valuations, sorted decreasing, as the arithmetic modules expect;
--   `type-decreasing`, `type-nonneg`, `type-degree`.
-- The valuation is a parameter with the weakest sufficient assumptions: any v : ℤ → ℕ. Monotonicity
-- under divisibility is not needed, because `type` sorts; it is what makes the unsorted list already
-- increasing, which `factors-chain` supplies to any caller that wants it.
-- This provides the profile data of `Arithmetic.ProfileDomination.ProfileBudget` and the per-module
-- fields of `Arithmetic.ExactSequenceSandwich.Certificate` from an actual matrix. The remaining input
-- those records need — that the three types come from an exact sequence of modules — is not a statement
-- about a single matrix and is still supplied as a hypothesis.
module Arithmetic.SmithType where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; _+_)
open import Data.Integer.Divisibility.Signed using (_∣_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; D; normal)
open import Arithmetic.SortedConcat using (Decreasing; module S)
open import Arithmetic.Majorization using (T)

open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Corner ZP.+-*-commutativeRing using (corner)

------------------------------------------------------------------------
-- The invariant factors of a Smith derivation

factors : ∀ {m n} {A : Matrix m n} → Smith A → List ℤ
factors (no-rows _) = []
factors (no-cols _) = []
factors (zeros _ _) = []
factors (pivot d _ _ _ sm) = + suc d ∷ factors sm

-- The pivot of a Smith form is its (0,0) entry, so divisibility of every entry of the remaining block
-- gives divisibility of the next factor.
factors-chain : ∀ {m n} {A : Matrix m n} (sm : Smith A) → Linked _∣_ (factors sm)
factors-chain (no-rows _) = []
factors-chain (no-cols _) = []
factors-chain (zeros _ _) = []
factors-chain (pivot d B eq div sm) = link sm div (factors-chain sm)
  where
  link : ∀ {m′ n′} {C : Matrix m′ n′} (s : Smith C) → (∀ i j → + suc d ∣ C i j) →
         Linked _∣_ (factors s) → Linked _∣_ (+ suc d ∷ factors s)
  link (no-rows _) _ _ = [-]
  link (no-cols _) _ _ = [-]
  link (zeros _ _) _ _ = [-]
  link (pivot d′ B′ eq′ _ _) dv l = PE.subst (+ suc d ∣_) (eq′ zero zero) (dv zero zero) ∷ l
