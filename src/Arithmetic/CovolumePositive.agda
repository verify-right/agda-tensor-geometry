{-# OPTIONS --safe --without-K #-}
-- The covolume² of a lattice basis is positive: a matrix B : ℤⁿ × a with trivial kernel has det (BᵀB) ≠ 0.
--
-- Proof.
--   1. A Smith form of B gives a saturation split B = J·F through ℤʳ, r = `Certificate.r` (`Arithmetic.Saturation.from-result`).
--      Since B has trivial kernel, r = a (`Arithmetic.KernelDimension.split-square`).
--   2. `Arithmetic.SmithMinor.Certificate.nonzero` gives an r × r minor of B that is not zero: rows i, columns j.
--   3. That minor is det (R·E) with R = B restricted to the rows i (an a × a matrix) and E the column selector of j. So
--      det R ≠ 0.
--   4. A nonzero a × a minor makes det (BᵀB) nonzero (`Matrix.GramPositive.gram-det-nonzero`, Cauchy–Binet).
-- Constructive; no choice beyond the Smith form already used in `Arithmetic.KernelDimension`.
-- Reference: M. Newman, Integral Matrices (1972), Ch. II, for the Smith form; F. R. Gantmacher, The Theory of Matrices,
-- Vol. 1, Ch. I §3 for determinantal rank.
module Arithmetic.CovolumePositive where

open import Data.Nat.Base as ℕ using (ℕ; _<_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Integer.Base using (ℤ; +_; ∣_∣; _*_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Selection (CommutativeRing.semiring ZP.+-*-commutativeRing) using (colsAt; select-cols)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; det-cong)
open import Matrix.GramProjector ZP.+-*-commutativeRing using (gram; gram-det)
open import Matrix.GramPositive ZP.+-*-commutativeRing using (rowsOf)
open import Matrix.GramPositiveInstances using (module ℤ-gram)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (Independent)
open import Integer.Smith using (smith)
open import Arithmetic.Saturation using (from-result)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.KernelDimension using (split-square)
open import Stuhler.IntegerCovolume using (covol²)

-- A nonzero minor on rows i, columns j gives a nonzero determinant of the row selection.
minor⇒rows : ∀ {n a} (B : Matrix n a) (i : Fin a → Fin n) (j : Fin a → Fin a) →
  det (λ x y → B (i x) (j y)) ≢ + 0 → ¬ det (rowsOf B (tabulate i)) ≡ + 0
minor⇒rows {n} {a} B i j ne z = ne (trans (det-cong selected) (trans (det-mul R E)
  (trans (cong (_* det E) (trans (det-cong rows) z)) (ZP.*-zeroˡ (det E)))))
  where
  R : Matrix a a
  R x y = B (i x) y
  E : Matrix a a
  E = colsAt j
  rows : ∀ x y → R x y ≡ rowsOf B (tabulate i) x y
  rows x y = cong (λ l → B l y) (sym (lookup∘tabulate i x))
  selected : (λ x y → B (i x) (j y)) ≋ R · E
  selected x y = sym (select-cols R j x y)

-- A basis with trivial kernel has a nonzero Gram determinant.
gram-nonzero : ∀ {n a} (B : Matrix n a) → Independent B → det (gram B) ≢ + 0
gram-nonzero {n} {a} B ind = go (Certificate.r s) (split-square ind (from-result s)) (Certificate.nonzero s)
  where
  s = smith B
  go : ∀ r → r ≡ a →
    (∃ λ (i : Fin r → Fin n) → ∃ λ (j : Fin r → Fin a) → det (λ x y → B (i x) (j y)) ≢ + 0) →
    det (gram B) ≢ + 0
  go .a refl (i , j , ne) = ℤ-gram.gram-det-nonzero B (tabulate i) (minor⇒rows B i j ne)

covol²-pos : ∀ {n a} (B : Matrix n a) → Independent B → 0 < covol² B
covol²-pos B ind = NP.n≢0⇒n>0 (λ z → gram-nonzero B ind (ZP.∣i∣≡0⇒i≡0 z))
