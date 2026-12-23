{-# OPTIONS --safe --without-K #-}
-- Over a finite field F_q, a sparse-plus-factor decomposition M = S + U·V has rank (M − S) ≤ r:
-- the low-rank part U·V has rank at most the factorization size r (`rank-low`).
-- Proof: rank(U·V) ≤ rank V (`LinearAlgebra.RankMono.rank-product`) and rank V ≤ r (`LinearAlgebra.KernelDimension.rank≤rows`).
-- The converse (every M with rank(M − S) ≤ r is S + U·V with r columns in U) needs a basis of the row space with
-- rank-many rows.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Matrix.SparseFactorRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Properties using (≤-trans)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (comb)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Field) using (Matrix)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import Matrix.SparseFactor Field using (SFw; U; V)

rank-low : ∀ {m n r B} {M : Matrix m n} (X : SFw r B M) →
  Solve.rank (λ i j → comb (U X i) (V X) j) ≤ r
rank-low X = ≤-trans (rank-product (U X) (V X)) (rank≤rows (V X))

-- M − S is the matrix of row combinations of V with the rows of U as coefficients.
decomp : ∀ {m n r B} {M : Matrix m n} (X : SFw r B M) i j → M i j ≡ (SFw.S X i j ⊕ comb (U X i) (V X) j)
decomp X i j = SFw.eq X i j
