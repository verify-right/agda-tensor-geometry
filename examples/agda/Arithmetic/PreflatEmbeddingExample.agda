{-# OPTIONS --safe --without-K #-}
-- Rational tensors with three legs: the embedding into the preflat tensor world satisfies the
-- hypotheses of `PreflatRegroup.Regroup` and (for the nonzero part) `PreflatGrouping.Triangle`.
-- No preflat is constructed; this only instantiates the world and the embedding.
module Arithmetic.PreflatEmbeddingExample where

open import Data.Nat.Base using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (refl)
open import Arithmetic.PreflatRational
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 2 using (world)
open import Arithmetic.PreflatEmbedding ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 2
import Arithmetic.PreflatRegroup ℚ-semiring world as RG

-- Regrouping of sites for every shape split of total length 3.
open RG.Regroup 3 emb emb-restr emb-kron (λ m ds p q → emb-unit m p q)
  using () renaming (emb-regroup to regroup₃)

-- The 2×2 triangle tensor (w = 1) is nonzero.
open Triangle refl using (embᵗ-nz)
nz₁ = embᵗ-nz 1
