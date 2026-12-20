{-# OPTIONS --safe --without-K #-}
-- Pulling a two-error split back along arbitrary row and column maps.
--
-- `Split d Y` (Integer.TwoError, agda-linear-algebra, pinned commit
-- e1633a8a3b0fa7303aada1072b2a004b98fa9303,
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda)
-- records a corrected approximation A ≤d-close≥ C of an integer matrix Y,
-- with G = C − A the high error and L = Y − C the low error. Given arbitrary
-- reindexing maps ρ : Fin m′ → Fin m and γ : Fin n′ → Fin n on rows and
-- columns — not assumed injective — `slice ρ γ` restricts A and C entrywise
-- along (ρ, γ) and produces a `Split d` for the sliced matrix
-- Y′ i j = Y (ρ i) (γ j), at the same divisor d.
--
-- L is not an independent field of Split: it is *defined* as Y − C. So
-- slicing commutes with taking L for a purely definitional reason — both
-- "slice Y and C, then subtract" and "subtract, then slice the result"
-- normalize to the same term Y (ρ i) (γ j) − C (ρ i) (γ j). No hypothesis on
-- ρ, γ is needed; `slice-L` holds by `refl`.
--
-- Repeated indices in ρ or γ are allowed: neither is assumed injective.
-- Energy (Matrix.Frobenius.energy, agda-linear-algebra, same pinned commit)
-- is NOT claimed to decrease, or even to be preserved, under such a slice.
-- Duplicating a row duplicates its contribution to the sum of squares, so a
-- repeated-index slice can strictly *increase* energy; this is a feature of
-- slicing with non-injective maps, not a defect of the proof below.
-- SplitSliceExample exhibits a concrete 1×1 matrix sliced to 2×1 whose
-- energy strictly increases, witnessing that no energy bound can hold here
-- in general.
module Arithmetic.SplitSlice where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix)
open import Integer.TwoError
open Split using (A; C; multiple; L)

-- The matrix obtained from Y by reindexing rows along ρ and columns along γ.
-- ρ and γ need not be injective: repeated indices are allowed.
sliceMatrix : ∀ {m n m′ n′} → (Fin m′ → Fin m) → (Fin n′ → Fin n) →
  Matrix m n → Matrix m′ n′
sliceMatrix ρ γ Y i j = Y (ρ i) (γ j)

-- Pulling Split d Y back along ρ, γ: the same divisor d, with A and C
-- restricted entrywise along (ρ, γ); the divisibility witness restricts
-- along the same reindexing.
slice : ∀ {m n m′ n′} (ρ : Fin m′ → Fin m) (γ : Fin n′ → Fin n)
  {d : ℤ} {Y : Matrix m n} → Split d Y → Split d (sliceMatrix ρ γ Y)
slice ρ γ P = split (sliceMatrix ρ γ (A P)) (sliceMatrix ρ γ (C P))
  (λ i j → multiple P (ρ i) (γ j))

-- The low-error term commutes with slicing: taking L after slicing agrees,
-- entrywise, with slicing after taking L. Both sides reduce to
-- Y (ρ i) (γ j) − C P (ρ i) (γ j), so this holds for every ρ, γ (injective
-- or not) by the definitions of slice, sliceMatrix and L alone.
slice-L : ∀ {m n m′ n′} (ρ : Fin m′ → Fin m) (γ : Fin n′ → Fin n)
  {d : ℤ} {Y : Matrix m n} (P : Split d Y) (i : Fin m′) (j : Fin n′) →
  L (slice ρ γ P) i j ≡ sliceMatrix ρ γ (L P) i j
slice-L ρ γ P i j = refl
