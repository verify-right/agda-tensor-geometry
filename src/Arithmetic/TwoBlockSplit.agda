{-# OPTIONS --safe --without-K #-}
-- Two-block split of an integer determinant (piece (b) of the block-sparse minor lemma).
--
-- Let N be a square integer matrix of size k + n, with rows and columns split as k + n. If the lower-left
-- block vanishes, that is N (k ↑ʳ i) (j ↑ˡ n) = 0 for all i : Fin n, j : Fin k, then
--     det N = det P · det S,   P = top-left block,   S = bottom-right block.      (`two-block`)
-- Proof: N agrees entrywise with the block upper triangular matrix [P C; 0 S] of
-- `Matrix.Determinant.BlockTriangular.ut`, where C is the top-right block; then `det-ut` applies.
-- The same argument with the zero block in the other corner gives the transposed statement; it is not
-- needed here.
--
-- Use: a matrix whose label classes are contiguous and whose first class sits in the top-left corner
-- splits off that class; iterating gives a product over classes (piece (b), second step).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, §4 (block triangular determinants).
module Arithmetic.TwoBlockSplit where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Integer.Base using (ℤ; 0ℤ; _*_)
import Data.Integer.Properties as IP
open import Algebra.Bundles using (CommutativeRing)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix)
open import Matrix.BlockCat (CommutativeRing.semiring IP.+-*-commutativeRing)
  using (fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; hcat; vcat)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong)
open import Matrix.Determinant.BlockTriangular IP.+-*-commutativeRing using (ut; det-ut)

-- Blocks of a square matrix of size k + n. Rows and columns are split as k + n.
top : (k n : ℕ) → Matrix (k ℕ.+ n) (k ℕ.+ n) → Matrix k k
top k n N i j = N (i ↑ˡ n) (j ↑ˡ n)

right : (k n : ℕ) → Matrix (k ℕ.+ n) (k ℕ.+ n) → Matrix k n
right k n N i j = N (i ↑ˡ n) (k ↑ʳ j)

bottom : (k n : ℕ) → Matrix (k ℕ.+ n) (k ℕ.+ n) → Matrix n n
bottom k n N i j = N (k ↑ʳ i) (k ↑ʳ j)

zeros : ∀ {a b} → Matrix a b
zeros _ _ = 0ℤ

-- The splitting theorem.
two-block : ∀ {k n} (N : Matrix (k ℕ.+ n) (k ℕ.+ n)) →
  (∀ (i : Fin n) (j : Fin k) → N (k ↑ʳ i) (j ↑ˡ n) ≡ 0ℤ) → det N ≡ det (top k n N) * det (bottom k n N)
two-block {k} {n} N low = P.trans (det-cong entry) (det-ut (top k n N) (right k n N) (bottom k n N))
  where
  U : Matrix (k ℕ.+ n) (k ℕ.+ n)
  U = vcat (hcat (top k n N) (right k n N)) (hcat (zeros {n} {k}) (bottom k n N))

  entry-tl : ∀ i j → N (i ↑ˡ n) (j ↑ˡ n) ≡ U (i ↑ˡ n) (j ↑ˡ n)
  entry-tl i j = P.sym (P.trans (vcat-↑ˡ (hcat (top k n N) (right k n N)) (hcat (zeros {n} {k}) (bottom k n N)) i (j ↑ˡ n))
                                (hcat-↑ˡ (top k n N) (right k n N) i j))

  entry-tr : ∀ i j → N (i ↑ˡ n) (k ↑ʳ j) ≡ U (i ↑ˡ n) (k ↑ʳ j)
  entry-tr i j = P.sym (P.trans (vcat-↑ˡ (hcat (top k n N) (right k n N)) (hcat (zeros {n} {k}) (bottom k n N)) i (k ↑ʳ j))
                                (hcat-↑ʳ (top k n N) (right k n N) i j))

  entry-bl : ∀ i j → N (k ↑ʳ i) (j ↑ˡ n) ≡ U (k ↑ʳ i) (j ↑ˡ n)
  entry-bl i j = P.trans (low i j) (P.sym (P.trans (vcat-↑ʳ (hcat (top k n N) (right k n N)) (hcat (zeros {n} {k}) (bottom k n N)) i (j ↑ˡ n))
                                                  (hcat-↑ˡ (zeros {n} {k}) (bottom k n N) i j)))

  entry-br : ∀ i j → N (k ↑ʳ i) (k ↑ʳ j) ≡ U (k ↑ʳ i) (k ↑ʳ j)
  entry-br i j = P.sym (P.trans (vcat-↑ʳ (hcat (top k n N) (right k n N)) (hcat (zeros {n} {k}) (bottom k n N)) i (k ↑ʳ j))
                                (hcat-↑ʳ (zeros {n} {k}) (bottom k n N) i j))

  entry : ∀ a b → N a b ≡ U a b
  entry = fin-cases k n (λ a → ∀ b → N a b ≡ U a b)
    (λ i → fin-cases k n (λ b → N (i ↑ˡ n) b ≡ U (i ↑ˡ n) b) (entry-tl i) (entry-tr i))
    (λ i → fin-cases k n (λ b → N (k ↑ʳ i) b ≡ U (k ↑ʳ i) b) (entry-bl i) (entry-br i))
