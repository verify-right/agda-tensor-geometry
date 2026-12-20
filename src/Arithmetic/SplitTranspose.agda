{-# OPTIONS --safe --without-K #-}
-- Transposing a two-error split.
--
-- `Split d Y` (Integer.TwoError, agda-linear-algebra, pinned commit
-- e1633a8a3b0fa7303aada1072b2a004b98fa9303,
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda)
-- records a corrected approximation A ≤d-close≥ C of an integer matrix Y,
-- with G = C − A the high error and L = Y − C the low error, and compares L
-- against Y through the relative Frobenius tolerance `Within u v`.
--
-- `energy` (Matrix.Frobenius.energy, same pinned commit,
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda)
-- is `tr (A · A ᵀ)`, the sum of squares of all entries. Transposing a matrix
-- permutes its entries, so it does not change that sum:
--
--     energy-transpose : energy (A ᵀ) ≡ energy A
--
-- The proof reuses `Matrix.Trace.tr-cyclic`, trace cyclicity for rectangular
-- factors (already the double-sum exchange `Matrix.Base.∑-comm`, applied once
-- inside `tr-cyclic`): tr (A · Aᵀ) ≈ tr (Aᵀ · A) = tr (Aᵀ · (Aᵀ)ᵀ) =
-- energy (Aᵀ), since (Aᵀ)ᵀ = A definitionally.
--
-- Transposing `Split d Y` to `Split d (Y ᵀ)` replaces the two projections A,
-- C by Aᵀ, Cᵀ. The side condition d ∣ (C − A) transports to d ∣ (Cᵀ − Aᵀ) for
-- a purely definitional reason, exactly as in `Arithmetic.SplitSlice`: Cᵀ
-- and Aᵀ are obtained from C and A by swapping their two arguments, so
-- (Cᵀ − Aᵀ) i j and (C − A) j i normalize to the same term. The derived low
-- error transports the same way: L (transpose P) i j and (L P ᵀ) i j both
-- normalize to Y j i − C j i, so `transpose-L` holds by `refl`.
--
-- Because `Within u v` is stated purely in terms of `energy L` and
-- `energy Y`, and `energy` is transpose-invariant, `Within u v` holds for a
-- split exactly when it holds for its transpose:
--
--     Within-transpose : Within P u v ⇔ Within (transpose P) u v
module Arithmetic.SplitTranspose where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Integer.Base using (ℤ; +_; _≤_; _*_)
import Data.Integer.Properties as Z
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst₂; sym)

open import Integer.TwoError using (Split; split; module Split)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix; _ᵀ)
open import Matrix.Trace R using (tr-cyclic)
open import Matrix.Frobenius R using (energy)
open Split

------------------------------------------------------------------------
-- Energy does not see transposition

-- energy (A ᵀ) ≡ energy A, by trace cyclicity applied to A and A ᵀ:
-- tr (A · A ᵀ) ≈ tr (A ᵀ · A) = tr (A ᵀ · (A ᵀ) ᵀ) = energy (A ᵀ), since
-- (A ᵀ) ᵀ ≡ A definitionally.
energy-transpose : ∀ {m n} (A : Matrix m n) → energy (A ᵀ) ≡ energy A
energy-transpose A = sym (tr-cyclic A (A ᵀ))

------------------------------------------------------------------------
-- Transposing a split

-- Transpose A and C; the divisibility side condition and the derived low
-- error both transport by swapping the two index arguments, a definitional
-- equality.
transpose : ∀ {m n d} {Y : Matrix m n} → Split d Y → Split d (Y ᵀ)
transpose P = split (A P ᵀ) (C P ᵀ) (λ i j → multiple P j i)

-- The derived low error of the transposed split is the transpose of the
-- original low error: both sides normalize to Y j i − C j i.
transpose-L : ∀ {m n d} {Y : Matrix m n} (P : Split d Y) i j →
  L (transpose P) i j ≡ (L P ᵀ) i j
transpose-L P i j = refl

------------------------------------------------------------------------
-- Within transports both ways across transposition

-- Within u v holds for a split exactly when it holds for its transpose:
-- both energies in the defining inequality are transpose-invariant.
Within-transpose : ∀ {m n d u v} {Y : Matrix m n} (P : Split d Y) →
  Within P u v ⇔ Within (transpose P) u v
Within-transpose {m} {n} {u = u} {v} {Y} P = mk⇔ to from
  where
  k1 : ℤ
  k1 = + (suc v N.* suc v)

  k2 : ℤ
  k2 = + (u N.* u)

  eL : energy (L (transpose P)) ≡ energy (L P)
  eL = energy-transpose (L P)

  eY : energy (Y ᵀ) ≡ energy Y
  eY = energy-transpose Y

  to : Within P u v → Within (transpose P) u v
  to = subst₂ _≤_ (cong (k1 *_) (sym eL)) (cong (k2 *_) (sym eY))

  from : Within (transpose P) u v → Within P u v
  from = subst₂ _≤_ (cong (k1 *_) eL) (cong (k2 *_) eY)
