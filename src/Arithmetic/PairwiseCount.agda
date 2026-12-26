{-# OPTIONS --safe --without-K #-}
-- Counting core of the pairwise EPR bound for three legs (Chen–Yuan, arXiv:2611.28474v2, Theorem 3.2 as reported,
-- case k = 3, I = {1}).
--
-- Setting. Slice a 3-tensor T along leg 3 into n matrices Mᵢ. Let rᵢ = rank[M₁ … Mᵢ] − rank[M₁ … Mᵢ₋₁] and
-- R = Σ rᵢ, the rank of the flattening of T that separates leg 1. Greedy flushing (Arithmetic.GreedyFlush,
-- `flush-spans`) chooses a basis of leg 2 whose first rᵢ columns of Mᵢ span the new part of the image. The columns
-- so selected form a "staircase" of R pivots in the grid (leg 2) × (leg 3): slice i has pivots in columns 0,…,rᵢ−1.
-- Two EPR families are read off the staircase:
--   * leg 1–2: a slice with r pivots carries an identity block of size r, so q₁₂ ≥ maxᵢ rᵢ;
--   * leg 1–3: distinct slices with a pivot give independent unit blocks, so q₁₃ ≥ #{i | rᵢ ≠ 0}.
-- The counting step proved here is
--       R = Σᵢ rᵢ ≤ #{i | rᵢ ≠ 0} · maxᵢ rᵢ ≤ q₁₃ · q₁₂.
-- Both EPR extractions (the two inequalities above) are NOT derived in this module: they are the fields of
-- `PairwiseExtraction`, to be supplied by a restriction witness. Likewise the field-size hypothesis enters only
-- through the scalar supply of `Arithmetic.GreedyFlush` (|F| > R + 1 count there, not the weaker |F| > R).
module Arithmetic.PairwiseCount where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym)
open import Relation.Nullary.Decidable using (¬?)
open import Data.Nat.Properties using (_≟_)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
import Algebra.Properties.Semiring.Sum ℕP.+-*-semiring as SS
import Algebra.FinSum as FinSum

-- Pivot count of slice i, and the indicator that slice i has a pivot.
supp : ∀ {n} → (Fin n → ℕ) → Fin n → ℕ
supp r i = if does (¬? (r i ≟ 0)) then 1 else 0

private
  sum-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sum f ≤ sum g
  sum-mono = FinSum.related _≤_ ℕP.+-mono-≤ ℕP.≤-refl

  -- rᵢ ≤ m·[rᵢ ≠ 0] when rᵢ ≤ m, in the order `supp i * m`.
  r≤supp*m : ∀ r m → r ≤ m → r ≤ (if does (¬? (r ≟ 0)) then 1 else 0) * m
  r≤supp*m zero m _ = z≤n
  r≤supp*m (suc r) m le = ℕP.≤-trans le (ℕP.≤-reflexive (sym (ℕP.+-identityʳ m)))

-- Σ rᵢ ≤ (number of nonzero rᵢ) · bound.
sum≤supp*max : ∀ {n} (r : Fin n → ℕ) m → (∀ i → r i ≤ m) → sum r ≤ sum (supp r) * m
sum≤supp*max r m le = ℕP.≤-trans (sum-mono (λ i → r≤supp*m (r i) m (le i)))
  (ℕP.≤-reflexive (sym (SS.*-distribʳ-sum m (supp r))))

-- Named inputs: the two EPR extractions read off the flushed staircase.
record PairwiseExtraction {n} (r : Fin n → ℕ) (q₁₂ q₁₃ : ℕ) : Set where
  field
    wide : ∀ i → r i ≤ q₁₂          -- leg 1–2 EPR of size ≥ every rᵢ
    tall : sum (supp r) ≤ q₁₃       -- leg 1–3 EPR of size ≥ number of slices with a pivot

-- Product bound: the flattening rank Σ rᵢ is at most Q₁₃ · Q₁₂.
pairwise-bound : ∀ {n} {r : Fin n → ℕ} {q₁₂ q₁₃} → PairwiseExtraction r q₁₂ q₁₃ → sum r ≤ q₁₃ * q₁₂
pairwise-bound {r = r} {q₁₂} {q₁₃} E = ℕP.≤-trans (sum≤supp*max r q₁₂ wide) (ℕP.*-monoˡ-≤ q₁₂ tall)
  where open PairwiseExtraction E
