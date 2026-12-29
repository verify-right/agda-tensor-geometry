{-# OPTIONS --safe --without-K #-}
-- A nonzero integer determinant stays nonzero when the columns are reindexed by an injective map.
--
-- For injective σ : Fin n → Fin n, M · Qσ = (M i (σ j)) with Qσ = colsAt σ, and det Qσ is a unit
-- (det Pσ · det Qσ = 1). Hence det (M i (σ j)) = det M · det Qσ is nonzero iff det M is (`det-column-reindex-nonzero`).
-- The sign of σ is not computed; only nonvanishing is needed.
module Arithmetic.ColumnReindexNonzero where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Selection (CommutativeRing.semiring ZP.+-*-commutativeRing) using (rowsAt; colsAt; rowsAt-colsAt; select-cols)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong; det-mul; det-identity)

module _ {n : ℕ} (σ : Fin n → Fin n) (inj : ∀ {i j} → σ i ≡ σ j → i ≡ j) where

  det-colsAt-nonzero : det (colsAt σ) ≢ + 0
  det-colsAt-nonzero z = no1 one
    where
      no1 : + 1 ≢ + 0
      no1 ()
      one : + 1 ≡ + 0
      one = trans (sym (det-identity n))
            (trans (sym (det-cong (rowsAt-colsAt σ inj)))
              (trans (det-mul (rowsAt σ) (colsAt σ)) (trans (cong (det (rowsAt σ) ℤ.*_) z) (ZP.*-zeroʳ (det (rowsAt σ))))))

  det-column-reindex-nonzero : ∀ (M : Matrix n n) → det M ≢ + 0 → det (λ i j → M i (σ j)) ≢ + 0
  det-column-reindex-nonzero M nz z with ZP.i*j≡0⇒i≡0∨j≡0 (det M) {det (colsAt σ)}
        (trans (sym (det-mul M (colsAt σ))) (trans (det-cong (select-cols M σ)) z))
  ... | inj₁ e = nz e
  ... | inj₂ e = det-colsAt-nonzero e
