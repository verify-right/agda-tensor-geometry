{-# OPTIONS --safe --without-K #-}
-- Rescaling a two-error split by an integer multiplier.
--
-- `Integer.TwoError.Split d Y` records a rational approximation of an integer matrix Y at
-- denominator d: a coarse matrix A, a corrected matrix C with d ∣ (C - A), the derived gap
-- G = C - A and the derived residual L = Y - C (Split.decomposition recovers Y = A + G + L).
-- Multiplying every projection by an integer t gives a split of the scaled matrix tY at the
-- scaled denominator t·d, and the derived gap and residual scale by t as well:
--   rescale t : Split d Y → Split (t * d) (λ i j → t * Y i j)
--   G-scale   : Split.G (rescale t P) i j ≡ t * Split.G P i j
--   L-scale   : Split.L (rescale t P) i j ≡ t * Split.L P i j
-- This is denominator alignment: scaling a split by t preserves the multiple-of-d structure
-- (d ∣ (C - A) becomes t·d ∣ t·(C - A), by Data.Integer.Divisibility.Signed.*-monoʳ-∣) and both
-- derived error terms scale entrywise by t, since G and L are themselves differences of scaled
-- projections.
module Arithmetic.SplitRescale where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; _*_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; *-monoʳ-∣)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym)

private R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix)
open import Integer.TwoError using (Split; split)

open Split

-- t * (c - a) ≡ t * c - t * a, the ring identity behind both scaling proofs.
private
  distrib : ∀ t c a → t * (c - a) ≡ t * c - t * a
  distrib = solve-∀

-- From Split d Y and an integer t, construct Split (t·d) (tY) with A and C scaled by t.
rescale : ∀ {m n d} {Y : Matrix m n} (t : ℤ) → Split d Y → Split (t * d) (λ i j → t * Y i j)
rescale {d = d} t P = split
  (λ i j → t * A P i j)
  (λ i j → t * C P i j)
  (λ i j → subst (t * d ∣_) (distrib t (C P i j) (A P i j)) (*-monoʳ-∣ t (multiple P i j)))

-- The derived gap G = C - A scales entrywise by t.
G-scale : ∀ {m n d} {Y : Matrix m n} (t : ℤ) (P : Split d Y) i j →
  G (rescale t P) i j ≡ t * G P i j
G-scale t P i j = sym (distrib t (C P i j) (A P i j))

-- The derived residual L = Y - C scales entrywise by t.
L-scale : ∀ {m n d} {Y : Matrix m n} (t : ℤ) (P : Split d Y) i j →
  L (rescale t P) i j ≡ t * L P i j
L-scale {Y = Y} t P i j = sym (distrib t (Y i j) (C P i j))
