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
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (cong₂; _≢_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_; I)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; det-cong; det-row-scale; det-identity; ∏)
open import Matrix.Adjugate ZP.+-*-commutativeRing using (adj; adjugate-diagonal; adjugate-off; row-linear)
open import Matrix.Determinant ZP.+-*-commutativeRing using (D)
open import Data.Vec.Base using (tabulate; _[_]≔_)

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
