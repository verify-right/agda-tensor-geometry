{-# OPTIONS --safe --without-K #-}
-- A nonzero minor contains nonzero minors of every smaller size.
--
-- If det A_{I,J} ≠ 0 for k selected rows and columns, then for every s ≤ k there are s of them, with
-- det A_{I′,J′} ≠ 0 (`minor-descent`). One step: Laplace expansion along the first row,
-- det M = Σ_a ± M_{0a} det(M with row 0 and column a removed), has a nonzero term unless det M = 0
-- (`minor-step`); iterate.
module Arithmetic.MinorDescent where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; punchIn) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Nullary.Negation using (¬∃⇒∀¬)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; sum-cong-≋; sum-zero)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.LaplaceFirstRow ZP.+-*-commutativeRing using (det-first-row; minor; ep)

minor-step : ∀ {n} (M : Matrix (suc n) (suc n)) → det M ≢ + 0 → ∃ λ a → det (minor a M) ≢ + 0
minor-step {n} M nz with any? (λ a → ¬? (det (minor a M) ZP.≟ + 0))
... | yes ex = ex
... | no ¬ex = ⊥-elim (nz (trans (det-first-row M)
      (trans (sum-cong-≋ {suc n} term-zero) (sum-zero (suc n)))))
  where
    zr : ∀ e u → e ℤ.* (u ℤ.* + 0) ≡ + 0
    zr = solve-∀
    zero-minor : ∀ a → det (minor a M) ≡ + 0
    zero-minor a with det (minor a M) ZP.≟ + 0
    ... | yes e = e
    ... | no ne = ⊥-elim (¬∃⇒∀¬ ¬ex a ne)
    term-zero : ∀ a → ep (toℕ a) ℤ.* (M fz a ℤ.* det (minor a M)) ≡ + 0
    term-zero a = trans (cong (λ t → ep (toℕ a) ℤ.* (M fz a ℤ.* t)) (zero-minor a)) (zr (ep (toℕ a)) (M fz a))

-- Selections of s rows and columns from a larger nonzero minor.
minor-descent : ∀ {m n} (A : Matrix m n) (s d : ℕ) (I : Fin (d + s) → Fin m) (J : Fin (d + s) → Fin n) →
  det (λ a b → A (I a) (J b)) ≢ + 0 →
  ∃ λ (I′ : Fin s → Fin m) → ∃ λ (J′ : Fin s → Fin n) → det (λ a b → A (I′ a) (J′ b)) ≢ + 0
minor-descent A s zero I J nz = I , J , nz
minor-descent A s (suc d) I J nz with minor-step (λ a b → A (I a) (J b)) nz
... | a , nz′ = minor-descent A s d (λ i → I (fs i)) (λ j → J (punchIn a j)) nz′

-- A nonzero r-minor gives a nonzero (k+1)-minor for every k < r.
rank-prefix : ∀ {m n} (A : Matrix m n) (r : ℕ) (I : Fin r → Fin m) (J : Fin r → Fin n) →
  det (λ a b → A (I a) (J b)) ≢ + 0 → ∀ k → suc k ℕ.≤ r →
  ∃ λ (I′ : Fin (suc k) → Fin m) → ∃ λ (J′ : Fin (suc k) → Fin n) → det (λ a b → A (I′ a) (J′ b)) ≢ + 0
rank-prefix A r I J nz k lt with NP.m≤n⇒∃[o]m+o≡n lt
... | o , e = go o (trans (NP.+-comm o (suc k)) e) I J nz
  where
    go : ∀ {r} d → d + suc k ≡ r → (I : Fin r → Fin _) (J : Fin r → Fin _) → det (λ a b → A (I a) (J b)) ≢ + 0 →
         ∃ λ (I′ : Fin (suc k) → Fin _) → ∃ λ (J′ : Fin (suc k) → Fin _) → det (λ a b → A (I′ a) (J′ b)) ≢ + 0
    go d refl I J nz = minor-descent A (suc k) d I J nz
