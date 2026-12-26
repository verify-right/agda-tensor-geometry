{-# OPTIONS --safe --without-K #-}
-- One shared index of size 1, Y = Z = (1), G = E = 0, b = 0, q = 1, ε = 0, t = 0, d/n = 1/1.
-- `rank-retention` gives 1·((1−0)·1) ≤ (0+1)·1·1.
module Matrix.RankRetentionTheoremExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin; zero)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (refl)
open import Arithmetic.RationalRankEntry using (rank-identity)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (I)
open import Matrix.SharedIdentity using (Embedding; embed)
open import Matrix.RankRetentionTheorem
open import Algebra.RationalAMGM using (ν)
open import Matrix.FrobeniusTriangle using (frob)

Z G E : Fin 1 → Fin 1 → ℚ
Z = I
G _ _ = 0ℚ
E _ _ = 0ℚ

emb : Embedding (1 N.* 1) 1
emb = embed (λ i → i) (λ p → p)

result = rank-retention {b = 0} {q = 1} {d = 1} {n = 1} Z G (λ _ _ → + 1) (λ _ _ → + 0) (rank-identity 1)
  (λ { zero zero → refl }) (λ _ _ → refl) 0ℚ 0ℚ (Q.≤-refl) (Q.≤-refl) (Q.≤-refl) {1} {1} {1} emb emb zero zero E
  (λ { zero zero → refl }) (Q.≤-refl)
