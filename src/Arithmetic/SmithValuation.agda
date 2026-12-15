{-# OPTIONS --safe --without-K #-}
-- p-adic valuation of the determinant: v_p(det A) = Σᵢ v_p(dᵢ), and the residue budget.
--
-- For a prime p and det A ≠ 0 every Smith entry dᵢ is nonzero, and `NumberTheory.Valuation.multiply`
-- turns the factorizations ∣dᵢ∣ = p^aᵢ uᵢ (p ∤ uᵢ) into a factorization of ∣det A∣ = ∏ ∣dᵢ∣ with exponent
-- Σᵢ aᵢ. Additivity uses primality (Euclid's lemma); for a composite base only the inequality
-- p^Σ aᵢ ∣ ∏ dᵢ survives, and `Arithmetic.DeterminantBudget` needs only b^aᵢ ∣ dᵢ.
-- det A = 0 is excluded: then some dᵢ = 0 and no finite valuation exists.
-- Combined with `Arithmetic.DeterminantBudget.budget`: v_p(det A) ≤ Σ_{j<N} δⱼ.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.SmithValuation (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (_≤_; _<_; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_)
import Data.Nat.Divisibility as NDiv
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (∣ᵤ⇒∣)
import Data.Integer.Divisibility.Signed
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; ∏)
open import NumberTheory.Valuation q using (Factorization; factorization; exponent; unit; equation; coprime; multiply; factorize; p)
open import Arithmetic.SmithDeterminant using (diag; det-smith)
open import Arithmetic.DeterminantBudget using (sumN; budget)
open import Arithmetic.SmithResidue using (Bound)
open import Arithmetic.TailCount using (sumRange)
open import Arithmetic.DiagonalNecessity using (pw)

prodN : ∀ {n} → (Fin n → ℕ) → ℕ
prodN {ℕ.zero} g = 1
prodN {suc n} g = g fz ℕ.* prodN (λ i → g (fs i))

abs-∏ : ∀ {n} (f : Fin n → ℤ) → ℤ.∣ ∏ f ∣ ≡ prodN (λ i → ℤ.∣ f i ∣)
abs-∏ {ℕ.zero} f = refl
abs-∏ {suc n} f = trans (ZP.abs-* (f fz) (∏ (λ i → f (fs i)))) (cong (λ z → ℤ.∣ f fz ∣ ℕ.* z) (abs-∏ (λ i → f (fs i))))

-- |det A| = ∏ |dᵢ|.
abs-det : ∀ {n} (A : Matrix n n) → ℤ.∣ det A ∣ ≡ prodN (λ i → ℤ.∣ diag A i ∣)
abs-det A with det-smith A
... | inj₁ e = trans (cong ℤ.∣_∣ e) (abs-∏ (diag A))
... | inj₂ e = trans (cong ℤ.∣_∣ e) (trans (ZP.∣-i∣≡∣i∣ (∏ (diag A))) (abs-∏ (diag A)))

-- A zero factor makes the product zero.
prodN-zero : ∀ {n} (g : Fin n → ℕ) i → g i ≡ 0 → prodN g ≡ 0
prodN-zero g fz e = cong (λ z → z ℕ.* prodN (λ j → g (fs j))) e
prodN-zero g (fs i) e = trans (cong (λ z → g fz ℕ.* z) (prodN-zero (λ j → g (fs j)) i e)) (NP.*-zeroʳ (g fz))

-- Factorizations multiply, and their exponents add.
p≢1 : p ≢ 1
p≢1 ()

prodF : ∀ {n} (g : Fin n → ℕ) → (∀ i → Factorization (g i)) → Factorization (prodN g)
prodF {ℕ.zero} g F = factorization 0 1 refl (λ h → p≢1 (NDiv.∣1⇒≡1 h))
prodF {suc n} g F = multiply pp (F fz) (prodF (λ i → g (fs i)) (λ i → F (fs i)))

prodF-exponent : ∀ {n} (g : Fin n → ℕ) (F : ∀ i → Factorization (g i)) → exponent (prodF g F) ≡ sumN (λ i → exponent (F i))
prodF-exponent {ℕ.zero} g F = refl
prodF-exponent {suc n} g F = cong (λ z → exponent (F fz) ℕ.+ z) (prodF-exponent (λ i → g (fs i)) (λ i → F (fs i)))

-- Factorizations of equal numbers have the same exponent after transport.
transport : ∀ {a b} → a ≡ b → (F : Factorization a) → Σ (Factorization b) λ G → exponent G ≡ exponent F
transport refl F = F , refl

-- v_p(det A) = Σᵢ v_p(dᵢ).
valuation-det : ∀ {n} (A : Matrix n n) → det A ≢ + 0 →
  Σ (∀ i → Factorization ℤ.∣ diag A i ∣) λ F →
  Σ (Factorization ℤ.∣ det A ∣) λ G → exponent G ≡ sumN (λ i → exponent (F i))
valuation-det A nz = F , proj₁ T , trans (proj₂ T) (prodF-exponent _ F)
  where
  nonzero : ∀ i → ℤ.∣ diag A i ∣ ≢ 0
  nonzero i e = nz (ZP.∣i∣≡0⇒i≡0 (trans (abs-det A) (prodN-zero _ i e)))
  F : ∀ i → Factorization ℤ.∣ diag A i ∣
  F i = factorize ℤ.∣ diag A i ∣ {{ℕ.≢-nonZero (nonzero i)}}
  T = transport (sym (abs-det A)) (prodF (λ i → ℤ.∣ diag A i ∣) F)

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
