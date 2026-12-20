{-# OPTIONS --safe --without-K #-}
-- Left multiplication of a two-error split by an integer matrix.
--
-- A split P : Split d Y of an integer matrix Y stores an approximation A and
-- a corrected approximation C with d ∣ (C − A) entrywise. Its high error is
-- G = C − A and its low error is L = Y − C (`Integer.TwoError`). For an
-- integer matrix M with as many columns as Y has rows, `left M P` splits M·Y
-- at the same d with approximations M·A and M·C. Results:
--
--   `left`    Split d Y → Split d (M · Y), with A, C replaced by M·A, M·C
--             (both hold by definition);
--   `left-G`  G (left M P) = M · G P entrywise;
--   `left-L`  L (left M P) = M · L P entrywise.
--
-- Proof. Matrix multiplication by M is additive and commutes with negation:
-- (M·B − M·A)ᵢⱼ = Σₗ Mᵢₗ (Bₗⱼ − Aₗⱼ) (`·-sub`, from distributivity of the
-- finite sum over + and −). With B = C this is the high-error formula; with
-- B = Y it is the low-error formula. Each term Mᵢₗ Gₗⱼ is divisible by d, so
-- the sum is divisible by d (`Integer.Smith.∣-sum`).
--
-- Context. "Arithmetic tensor geometry" (OpenAI, December 11, 2026 edition),
-- Definition 5.1, writes Xⁿ = Pₙ + Gₙ + Lₙ with a high error Gₙ divisible by
-- a power of two and a low error Lₙ of small absolute value:
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12
-- §9.2 (How substitution affects precision) notes that integer weights
-- preserve the divisibility of the high error under summation, while the low
-- error is enlarged by the absolute weights:
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=37
-- `left` is the exact, finite form of the first observation for one integer
-- matrix acting on the row index.
--
-- Scope. `left` does not transport the relative tolerance `Within`, even for
-- small M: M can annihilate Y but not L (`Arithmetic.SplitLeftExample`).
module Arithmetic.SplitLeft where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; _+_; _-_; _*_; -_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣n⇒∣m*n)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; subst)
open import Integer.TwoError using (Split; split; module Split)
open import Integer.Smith using (∣-sum)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing
open import Matrix.Kronecker R using (Matrix; _·_; sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Z.+-*-commutativeRing) using (∑-distrib-+)
open import Matrix.Ring (CommutativeRing.ring Z.+-*-commutativeRing) using (sum-neg)
open Split

------------------------------------------------------------------------
-- Linearity of finite sums and of left multiplication

-- Σ (f − g) = Σ f − Σ g.
sum-sub : ∀ {k} (f g : Fin k → ℤ) → sum (λ l → f l - g l) ≡ sum f - sum g
sum-sub {k} f g = trans (∑-distrib-+ {k} f (λ l → - g l)) (cong (sum f +_) (sum-neg {k} g))

-- (M · (B − A))ᵢⱼ = (M·B)ᵢⱼ − (M·A)ᵢⱼ.
·-sub : ∀ {k m n} (M : Matrix k m) (B A : Matrix m n) i j →
  (M · (λ l j′ → B l j′ - A l j′)) i j ≡ (M · B) i j - (M · A) i j
·-sub {m = m} M B A i j =
  trans (sum-cong-≋ {m} (λ l → distrib (M i l) (B l j) (A l j))) (sum-sub {m} _ _)
  where
  distrib : ∀ a b c → a * (b - c) ≡ a * b - a * c
  distrib a b c = trans (Z.*-distribˡ-+ a b (- c)) (cong (a * b +_) (sym (Z.neg-distribʳ-* a c)))

------------------------------------------------------------------------
-- Left action on splits

left : ∀ {k m n d} (M : Matrix k m) {Y : Matrix m n} → Split d Y → Split d (M · Y)
left {d = d} M P = split (M · A P) (M · C P) (λ i j →
  subst (d ∣_) (·-sub M (C P) (A P) i j)
    (∣-sum d _ (λ l → ∣n⇒∣m*n (M i l) (multiple P l j))))

module _ {k m n d} (M : Matrix k m) {Y : Matrix m n} (P : Split d Y) where

  left-G : ∀ i j → G (left M P) i j ≡ (M · G P) i j
  left-G i j = sym (·-sub M (C P) (A P) i j)

  left-L : ∀ i j → L (left M P) i j ≡ (M · L P) i j
  left-L i j = sym (·-sub M Y (C P) i j)
