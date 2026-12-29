{-# OPTIONS --safe --without-K #-}
-- Basis extension for integer matrices.
--
-- Let R, C select k rows and k columns of A with det A_{R,C} ≠ 0, and suppose A has a nonzero (k+1)-minor
-- (rows I₀, columns J₀). Then some column j and some selection I′ of k+1 rows have a nonzero minor on the
-- columns (j, C_0, …, C_{k-1}) (`basis-extension`).
-- Proof: otherwise every bordered minor vanishes, so by `GreedySpan.span-identity` every column of A satisfies
-- Δ·A_{i j} = Σ_b A_{i,C_b} a_b(j) with Δ = det A_{R,C}. Then Δ·A_{I₀,J₀} = U·C′ factors through k columns,
-- and `span-det-zero` gives det A_{I₀,J₀} = 0, a contradiction. Goodness is decidable
-- (`GreedyColumnChoice.good-col-dec`), so the contradiction yields a witness.
module Arithmetic.BasisExtension where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base as Fin using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬∃⇒∀¬)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.BorderedMinor using (bordered)
open import Arithmetic.GreedySpan using (coefficient; span-identity)
open import Arithmetic.RankDeficientDeterminant using (span-det-zero)
open import Arithmetic.GreedyColumnChoice using (Good; extC; good-col-dec)

module _ {m n k : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (C : Fin k → Fin n) (R : Fin k → Fin m)
  (nz : det (λ p q → A (R p) (C q)) ≢ + 0)
  (I₀ : Fin (suc k) → Fin m) (J₀ : Fin (suc k) → Fin n) (nz₀ : det (λ a b → A (I₀ a) (J₀ b)) ≢ + 0) where

  all-zero⇒false : (∀ j I′ → det (λ a b → A (I′ a) (extC A x k C j b)) ≡ + 0) → ⊥
  all-zero⇒false z = nz₀ (span-det-zero (λ a q → A (I₀ a) (J₀ q)) (λ a b → A (I₀ a) (C b))
      (λ b q → coefficient A R C (J₀ q) b) (det (λ p q → A (R p) (C q))) nz (λ a q → span-identity A R C (J₀ q) nz (van (J₀ q)) (I₀ a)))
    where
      van : ∀ j i → det (bordered (λ p q → A (R p) (C q)) (λ b → A i (C b)) (λ p → A (R p) j) (A i j)) ≡ + 0
      van j i = trans (det-cong {M = bordered (λ p q → A (R p) (C q)) (λ b → A i (C b)) (λ p → A (R p) j) (A i j)}
                         {N = λ a b → A (rows a) (extC A x k C j b)} eq) (z j rows)
        where
          rows : Fin (suc k) → Fin m
          rows fz = i
          rows (fs p) = R p
          eq : ∀ a b → bordered (λ p q → A (R p) (C q)) (λ b → A i (C b)) (λ p → A (R p) j) (A i j) a b ≡ A (rows a) (extC A x k C j b)
          eq fz fz = refl
          eq fz (fs b) = refl
          eq (fs a) fz = refl
          eq (fs a) (fs b) = refl

  basis-extension : ∃ λ j → ∃ λ I′ → Good A x k C j I′
  basis-extension with any? (λ j → good-col-dec A x k C j)
  ... | yes ex = ex
  ... | no ¬ex = ⊥-elim (all-zero⇒false (λ j I′ → zero-of j I′ (det (λ a b → A (I′ a) (extC A x k C j b)) ZP.≟ + 0)))
    where
      zero-of : ∀ j I′ → Dec (det (λ a b → A (I′ a) (extC A x k C j b)) ≡ + 0) → det (λ a b → A (I′ a) (extC A x k C j b)) ≡ + 0
      zero-of j I′ (yes e) = e
      zero-of j I′ (no ne) = ⊥-elim (¬∃⇒∀¬ ¬ex j (I′ , ne))
