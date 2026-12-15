{-# OPTIONS --safe --without-K #-}
-- The residue budget for the p-adic valuation of the determinant.
--
-- v_p(det A) ≤ Σ_{j<N} δⱼ when, for each j < N, the locus {w | A w ≡ 0 mod p^(j+1)} contains no family of more
-- than δⱼ vectors independent modulo p, and every v_p(dᵢ) ≤ N. Combines `Arithmetic.SmithValuation.valuation-det`
-- (v_p(det A) = Σ v_p(dᵢ)) with `Arithmetic.DeterminantBudget.budget`. Kept in its own module: the arguments are
-- generic in the factorizations F, G so that no term containing `smith A` is normalized (see SLOWNESS.md).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.SmithBudget (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (_≤_; _<_; _^_)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as NDiv
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (∣ᵤ⇒∣)
import Data.Integer.Divisibility.Signed
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import NumberTheory.Valuation q using (Factorization; exponent; unit; equation; p)
open import Arithmetic.SmithDeterminant using (diag)
open import Arithmetic.SmithValuation q pp using (valuation-det)
open import Arithmetic.DeterminantBudget using (sumN; budget)
open import Arithmetic.SmithResidue using (Bound)
open import Arithmetic.TailCount using (sumRange)
open import Arithmetic.DiagonalNecessity using (pw)

-- p^aᵢ ∣ dᵢ for the exponent aᵢ of a factorization of |dᵢ|.
divides-pw : ∀ {d : ℤ} (F : Factorization ℤ.∣ d ∣) → pw p (exponent F) Data.Integer.Divisibility.Signed.∣ d
divides-pw {d} F = ∣ᵤ⇒∣ (NDiv.divides (unit F) (trans (equation F) (NP.*-comm (p ^ exponent F) (unit F))))

-- The budget for given factorizations.
budget-from : ∀ {n} (A : Matrix n n) N (δ : ℕ → ℕ) (F : ∀ i → Factorization ℤ.∣ diag A i ∣)
  (G : Factorization ℤ.∣ det A ∣) → exponent G ≡ sumN (λ i → exponent (F i)) →
  (∀ i → exponent (F i) ≤ N) → (∀ j → j < N → Bound A (+ p) (pw p (suc j)) (δ j)) →
  exponent G ≤ sumRange N δ
budget-from A N δ F G e aN bound =
  NP.≤-trans (NP.≤-reflexive e) (budget A p (λ i → exponent (F i)) N δ (λ i → divides-pw (F i)) aN bound)

-- v_p(det A) ≤ Σ_{j<N} δⱼ when the residue loci of A bound independent families by δⱼ (j < N)
-- and every v_p(dᵢ) ≤ N.
valuation-budget : ∀ {n} (A : Matrix n n) (nz : det A ≢ + 0) N (δ : ℕ → ℕ) →
  (∀ (F : ∀ i → Factorization ℤ.∣ diag A i ∣) i → exponent (F i) ≤ N) →
  (∀ j → j < N → Bound A (+ p) (pw p (suc j)) (δ j)) →
  Σ (Factorization ℤ.∣ det A ∣) λ G → exponent G ≤ sumRange N δ
valuation-budget A nz N δ aN bound =
  let F , G , e = valuation-det A nz in G , budget-from A N δ F G e (aN F) bound
