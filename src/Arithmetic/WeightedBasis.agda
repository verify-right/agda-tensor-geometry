{-# OPTIONS --safe --without-K #-}
-- Fraction-free Cramer identity for determinants over ℤ.
--
-- For square X, C: let Y = C · adj X. Its entry (a,i) is D(X [i := row a of C]) (row linearity), and
--     det X · det Y = (det X)ⁿ · det C.
-- Proof: det Y = det C · det (adj X) and det X · det (adj X) = det (X · adj X) = det (det X · I) = (det X)ⁿ,
-- by `Matrix.Adjugate` (X · adj X = det X · I) and `det-mul`. No division is used; the second adjugate
-- identity adj X · X = det X · I is not needed.
module Arithmetic.WeightedBasis where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (cong₂; _≢_; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_; I)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; det-cong; det-row-scale; det-identity; ∏)
open import Matrix.Adjugate ZP.+-*-commutativeRing using (adj; adjugate-diagonal; adjugate-off; row-linear)
open import Matrix.Determinant ZP.+-*-commutativeRing using (D)
open import Data.Vec.Base using (tabulate; _[_]≔_)
open import Matrix.Determinant.Transpose ZP.+-*-commutativeRing using (det-transpose)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Arithmetic.DeterminantBudget using (sumN; sumN-+)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantRowPower using (∏-pw)
open import Arithmetic.DeterminantValuation using (row-column-power)
open import Data.Integer.Divisibility.Signed using (_∣_; divides)

private
  I-diag : ∀ {n} (i : Fin n) → I i i ≡ ℤ.+ 1
  I-diag {suc n} Fin.zero = refl
  I-diag {suc n} (Fin.suc i) = I-diag i

  I-off : ∀ {n} (i j : Fin n) → i ≢ j → I i j ≡ ℤ.+ 0
  I-off Fin.zero Fin.zero ne = ⊥-elim (ne refl)
  I-off Fin.zero (Fin.suc j) ne = refl
  I-off (Fin.suc i) Fin.zero ne = refl
  I-off (Fin.suc i) (Fin.suc j) ne = I-off i j (λ e → ne (cong Fin.suc e))

-- X · adj X = (det X)·I, entrywise.
X·adj : ∀ {n} (X : Matrix n n) i j → (X · adj X) i j ≡ det X ℤ.* I i j
X·adj X i j with i ≟ j
... | yes refl = trans (adjugate-diagonal X i) (sym (trans (cong (det X ℤ.*_) (I-diag i)) (ZP.*-identityʳ (det X))))
... | no ne = trans (adjugate-off X i j ne) (sym (trans (cong (det X ℤ.*_) (I-off i j ne)) (ZP.*-zeroʳ (det X))))

swap : ∀ x c d → x ℤ.* (c ℤ.* d) ≡ c ℤ.* (x ℤ.* d)
swap = solve-∀

-- ∏ of a constant.
pow : ℤ → ℕ → ℤ
pow d zero = ℤ.+ 1
pow d (suc n) = d ℤ.* pow d n

∏-const : ∀ n d → ∏ {n} (λ _ → d) ≡ pow d n
∏-const zero d = refl
∏-const (suc n) d = cong (d ℤ.*_) (∏-const n d)

-- det (det X · I) = (det X)ⁿ.
det-scalar : ∀ n d → det {n} (λ i j → d ℤ.* I i j) ≡ pow d n
det-scalar n d = trans (det-row-scale (λ _ → d) (I {n})) (trans (cong₂ ℤ._*_ (∏-const n d) (det-identity n)) (ZP.*-identityʳ (pow d n)))

-- det X · det (C · adj X) = (det X)ⁿ · det C.
cramer-det : ∀ {n} (X C : Matrix n n) → det X ℤ.* det (C · adj X) ≡ pow (det X) n ℤ.* det C
cramer-det {n} X C = begin
  det X ℤ.* det (C · adj X)          ≡⟨ cong (det X ℤ.*_) (det-mul C (adj X)) ⟩
  det X ℤ.* (det C ℤ.* det (adj X))  ≡⟨ swap (det X) (det C) (det (adj X)) ⟩
  det C ℤ.* (det X ℤ.* det (adj X))  ≡⟨ cong (det C ℤ.*_) (sym (det-mul X (adj X))) ⟩
  det C ℤ.* det (X · adj X)          ≡⟨ cong (det C ℤ.*_) (trans (det-cong {n} (X·adj X)) (det-scalar n (det X))) ⟩
  det C ℤ.* pow (det X) n            ≡⟨ ZP.*-comm (det C) _ ⟩
  pow (det X) n ℤ.* det C ∎
  where open E.≡-Reasoning

-- Replacement determinant: det of X with row i replaced by the row v.
replace : ∀ {n} → Matrix n n → Fin n → (Fin n → ℤ) → ℤ
replace X i v = D (tabulate X [ i ]≔ v)

-- Entries of C · adj X are the replacement determinants (Cramer's rule, row linearity).
cramer-entry : ∀ {n} (X C : Matrix n n) a i → (C · adj X) a i ≡ replace X i (C a)
cramer-entry X C a i = sym (row-linear (tabulate X) i (C a))

-- Exchange certificate for one competing row set C against the basis X:
-- every replacement determinant is 0 or satisfies p^(H_C a + v) ∣ p^(H_X i) · D(X[i := C a]).
Exchange : ∀ {n} → ℕ → Matrix n n → Matrix n n → (Fin n → ℕ) → (Fin n → ℕ) → ℕ → Set
Exchange p X C HX HC v = ∀ a i → replace X i (C a) ≡ ℤ.+ 0 ⊎ pw p (HC a ℕ.+ v) ∣ pw p (HX i) ℤ.* replace X i (C a)

private
  sumN-const : ∀ n v → sumN {n} (λ _ → v) ≡ n ℕ.* v
  sumN-const zero v = refl
  sumN-const (suc n) v = cong (v ℕ.+_) (sumN-const n v)

-- p^(Σ H_C + n v) ∣ p^(Σ H_X) · det (C · adj X).
exchange-divides : ∀ {n} p (X C : Matrix n n) (HX HC : Fin n → ℕ) v → Exchange p X C HX HC v →
  pw p (sumN HC ℕ.+ n ℕ.* v) ∣ pw p (sumN HX) ℤ.* det (C · adj X)
exchange-divides {n} p X C HX HC v ex = subst (λ t → pw p (sumN HC ℕ.+ n ℕ.* v) ∣ t) detW
  (subst (λ e → pw p e ∣ det W) eqexp main)
  where
  Y : Matrix n n
  Y = C · adj X
  -- W i a = p^(H_X i) · Y a i : the transposed Cramer matrix with row i scaled.
  W : Matrix n n
  W i a = pw p (HX i) ℤ.* Y a i
  c : Fin n → ℕ
  c a = HC a ℕ.+ v
  entries : ∀ i a → W i a ≡ ℤ.+ 0 ⊎ pw p (0 ℕ.+ c a) ∣ W i a
  entries i a with ex a i
  ... | inj₁ z = inj₁ (trans (cong (pw p (HX i) ℤ.*_) (cramer-entry X C a i))
                       (trans (cong (pw p (HX i) ℤ.*_) z) (ZP.*-zeroʳ (pw p (HX i)))))
  ... | inj₂ d = inj₂ (subst (λ t → pw p (0 ℕ.+ c a) ∣ t) (cong (pw p (HX i) ℤ.*_) (sym (cramer-entry X C a i))) d)
  main : pw p (sumN {n} (λ _ → 0) ℕ.+ sumN c) ∣ det W
  main = row-column-power {n} p W (λ _ → 0) c entries
  detW : det W ≡ pw p (sumN HX) ℤ.* det Y
  detW = trans (det-row-scale (λ i → pw p (HX i)) (λ i a → Y a i))
           (cong₂ ℤ._*_ (∏-pw p HX) (det-transpose Y))
  eqexp : sumN {n} (λ _ → 0) ℕ.+ sumN c ≡ sumN HC ℕ.+ n ℕ.* v
  eqexp = trans (cong (ℕ._+ sumN c) (trans (sumN-const n 0) (NP.*-zeroʳ n)))
            (trans (sumN-+ HC (λ _ → v)) (cong (sumN HC ℕ.+_) (sumN-const n v)))
