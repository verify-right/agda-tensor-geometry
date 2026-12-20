{-# OPTIONS --safe --without-K #-}
-- Two-sided multiplication of a two-error split by integer matrices.
--
-- A split P : Split d Y (`Integer.TwoError`) stores approximations A and C
-- of an integer matrix Y with d ∣ (C − A) entrywise; G = C − A is the high
-- error and L = Y − C the low error. `Arithmetic.SplitLeft.left` pushes P
-- through a left factor M. This module derives the right action and
-- composes the two. Results:
--
--   `right`     Split d Y → Split d (Y · N), with approximations A·N, C·N;
--   `right-A`, `right-C`, `right-G`, `right-L`
--               A, C, G and L of `right N P` are A·N, C·N, G·N and L·N;
--   `sandwich`  Split d Y → Split d ((M · Y) · N);
--   `sandwich-A`, `sandwich-C`, `sandwich-G`, `sandwich-L`
--               A, C, G and L of `sandwich M N P` are M·A·N, M·C·N, M·G·N
--               and M·L·N.
--
-- The right action is the left action conjugated by transposition:
-- Y·N = (Nᵀ·Yᵀ)ᵀ, so `right N` is `transpose ∘ left (N ᵀ) ∘ transpose`
-- (`Arithmetic.SplitTranspose.transpose`). That composite is a split of
-- (Nᵀ·Yᵀ)ᵀ, which equals Y·N entrywise but not definitionally. The fields
-- of `Split d Y` do not mention Y, so the same A, C and divisibility proof
-- form a split of Y·N; only the derived low error L = Y − C sees the change
-- of index, and `right-L` accounts for it by one use of
-- (Y·N)ᵀ = Nᵀ·Yᵀ (`Matrix.VecSystem.·-transpose`, agda-linear-algebra,
-- pinned commit e1633a8a3b0fa7303aada1072b2a004b98fa9303,
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/VecSystem.agda).
-- The formulas for G and L follow from `left-G` and `left-L` at Nᵀ, since
-- transposing a split transposes its two errors definitionally.
--
-- For the sandwich, (M·G·N)ᵢⱼ = Σₖ Σₗ Mᵢₖ Gₖₗ Nₗⱼ is again divisible by d,
-- and the low error becomes M·L·N. Hence M·Y·N = M·A·N + M·G·N + M·L·N, the
-- decomposition of `sandwich M N P`.
--
-- Context. "Arithmetic tensor geometry" (OpenAI, December 11, 2026 edition),
-- §9.2 (How substitution affects precision), notes that integer weights
-- preserve the divisibility of the high error, while the low error is
-- enlarged by the absolute weights:
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=37
--
-- Scope. Neither `right` nor `sandwich` transports the relative tolerance
-- `Within`: N can annihilate Y but not L (`Arithmetic.SplitSandwichExample`;
-- `Arithmetic.SplitLeftExample` for the left factor).
module Arithmetic.SplitSandwich where

open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Integer.TwoError using (Split; split; module Split)
import Data.Integer.Properties as Z
open import Data.Integer.Base using (_-_)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing
open import Matrix.Kronecker R using (Matrix; _·_; _ᵀ; ·-cong)
open import Matrix.VecSystem R using (·-transpose)
open import Arithmetic.SplitLeft using (left; left-G; left-L)
open import Arithmetic.SplitTranspose using (transpose)
open Split

------------------------------------------------------------------------
-- Right action, derived from the left action by transposition

right : ∀ {m n k d} (N : Matrix n k) {Y : Matrix m n} → Split d Y → Split d (Y · N)
right N P = split (A Q) (C Q) (multiple Q)
  where
  Q = transpose (left (N ᵀ) (transpose P))

module _ {m n k d} (N : Matrix n k) {Y : Matrix m n} (P : Split d Y) where

  right-A : ∀ i j → A (right N P) i j ≡ (A P · N) i j
  right-A i j = sym (·-transpose (A P) N j i)

  right-C : ∀ i j → C (right N P) i j ≡ (C P · N) i j
  right-C i j = sym (·-transpose (C P) N j i)

  -- G (right N P) i j and G (left (N ᵀ) (transpose P)) j i are the same term.
  right-G : ∀ i j → G (right N P) i j ≡ (G P · N) i j
  right-G i j = trans (left-G (N ᵀ) (transpose P) j i) (sym (·-transpose (G P) N j i))

  -- The index changes from (Nᵀ·Yᵀ)ᵀ to Y·N; correct the first term of Y − C.
  right-L : ∀ i j → L (right N P) i j ≡ (L P · N) i j
  right-L i j =
    trans (cong (_- C (right N P) i j) (·-transpose Y N j i))
      (trans (left-L (N ᵀ) (transpose P) j i) (sym (·-transpose (L P) N j i)))

------------------------------------------------------------------------
-- Two-sided action

sandwich : ∀ {l m n k d} (M : Matrix l m) (N : Matrix n k) {Y : Matrix m n} →
  Split d Y → Split d ((M · Y) · N)
sandwich M N P = right N (left M P)

module _ {l m n k d} (M : Matrix l m) (N : Matrix n k) {Y : Matrix m n} (P : Split d Y) where

  sandwich-A : ∀ i j → A (sandwich M N P) i j ≡ ((M · A P) · N) i j
  sandwich-A = right-A N (left M P)

  sandwich-C : ∀ i j → C (sandwich M N P) i j ≡ ((M · C P) · N) i j
  sandwich-C = right-C N (left M P)

  sandwich-G : ∀ i j → G (sandwich M N P) i j ≡ ((M · G P) · N) i j
  sandwich-G i j = trans (right-G N (left M P) i j)
    (·-cong {B = N} (left-G M P) (λ _ _ → refl) i j)

  sandwich-L : ∀ i j → L (sandwich M N P) i j ≡ ((M · L P) · N) i j
  sandwich-L i j = trans (right-L N (left M P) i j)
    (·-cong {B = N} (left-L M P) (λ _ _ → refl) i j)
