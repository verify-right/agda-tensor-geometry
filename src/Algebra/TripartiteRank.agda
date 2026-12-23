{-# OPTIONS --safe --without-K #-}
-- Rank of the 2-cycles of a tripartite table from the margin matrix.
--
-- Let Bd be the margin matrix (`Algebra.TripartiteSmith`) with Smith certificate U·Bd·V = D and kernel
-- matrix K (the rows of U at the zero rows of D, other rows 0). Then the zero rows of D index a basis of
-- the 2-cycles Z₂ = ker ∂₂:
--   * `basis-cycles`      each kept row of K is a 2-cycle;
--   * `basis-independent` a combination c·K = 0 has c = 0 on the zero rows of D (U is invertible,
--                         `Algebra.KernelRowsIndependent`);
--   * `basis-spanning`    every family of 2-cycles is an integer combination of the rows of K.
-- Hence rank Z₂ = nullity = N − (number of Smith pivots of Bd).
open import Data.Nat.Base using (ℕ)
module Algebra.TripartiteRank (a b c : ℕ) where

open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Integer.Smith using (smith; D)
import Algebra.TripartiteSmith as TS
open TS a b c
import Algebra.KernelRowsIndependent as KI

-- Zero rows of the Smith diagonal of the margin matrix.
ZeroRow : Fin N → Set
ZeroRow = KI.ZeroRow Bd

basis-cycles : ∀ r → Cycle (tab (K r))
basis-cycles = kernel-rows-cycles

basis-independent : (v : Fin N → ℤ) → (∀ l → sum (λ i → v i ℤ.* K i l) ≡ + 0) → ∀ i → ZeroRow i → v i ≡ + 0
basis-independent = KI.independent Bd

basis-spanning : ∀ {p} (V : Matrix p N) → (∀ r → Cycle (tab (V r))) → ∃ λ (L : Matrix p N) → L · K ≋ V
basis-spanning = cycles-generated
