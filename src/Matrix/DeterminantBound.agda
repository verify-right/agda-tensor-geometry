{-# OPTIONS --safe --without-K #-}
-- Determinant bound over ℚ without square roots.
--
-- For an s×s matrix A over ℚ with squared Frobenius norm ‖A‖² = ∑ᵢⱼ Aᵢⱼ²,
--   s^s · det(A)² ≤ (‖A‖²)^s.                                   (`det-bound`)
-- Proof: Hadamard's inequality det(A)² ≤ ∏ᵢ ‖rowᵢ A‖² (`Matrix.Hadamard`), then AM–GM
-- s^s ∏ᵢ xᵢ ≤ (∑ᵢ xᵢ)^s for the squared row norms xᵢ (`Algebra.RationalAMGM.amgm-ℚ`).
module Matrix.DeterminantBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂)
open import Function.Base using (_∘_)
import Algebra.RationalOrder as QO
open import Algebra.RationalAMGM using (ν; qsum; qprod; qpow; qpow-nonneg; amgm-ℚ; qsum-cong; ν-mono)
open import Matrix.Determinant QP.+-*-commutativeRing using (det; Row)
import Matrix.HadamardField

private
  zero-or-unit : ∀ p → p ≡ 0ℚ ⊎ Σ ℚ (λ q → p ℚ.* q ≡ 1ℚ)
  zero-or-unit p with p QP.≟ 0ℚ
  ... | yes e = inj₁ e
  ... | no ne = inj₂ (ℚ.1/_ p {{ℚ.≢-nonZero ne}} , QP.*-inverseʳ p {{ℚ.≢-nonZero ne}})

private module HQ = Matrix.HadamardField QP.+-*-commutativeRing QO.ordered QO.square-nonneg QP.≤-antisym zero-or-unit

-- ∑ᵢⱼ Aᵢⱼ².
frob : ∀ {s} → (Fin s → Row s) → ℚ
frob A = qsum (λ i → qsum (λ j → A i j ℚ.* A i j))

open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) using (sum)

private
  sum≡qsum : ∀ {n} (f : Fin n → ℚ) → sum f ≡ qsum f
  sum≡qsum {zero} f = refl
  sum≡qsum {suc n} f = cong (f zero ℚ.+_) (sum≡qsum (f ∘ suc))

  norms-qprod : ∀ {d k} (A : Fin d → Row k) → HQ.norms (tabulate A) ≡ qprod (λ i → HQ.dot (A i) (A i))
  norms-qprod {zero} A = refl
  norms-qprod {suc d} A = cong (HQ.dot (A zero) (A zero) ℚ.*_) (norms-qprod (A ∘ suc))

  dot-nonneg : ∀ {n} (r : Row n) → 0ℚ ≤ HQ.dot r r
  dot-nonneg {zero} r = QP.≤-refl
  dot-nonneg {suc n} r = QP.+-mono-≤ (QO.square-nonneg (r zero)) (dot-nonneg (r ∘ suc))

-- Squared Frobenius norm and squared row norms.
frob-rows : ∀ {s} (A : Fin s → Row s) → frob A ≡ qsum (λ i → HQ.dot (A i) (A i))
frob-rows A = qsum-cong (λ i → sym (sum≡qsum (λ j → A i j ℚ.* A i j)))

-- s^s · det(A)² ≤ ‖A‖^{2s}.
det-bound : ∀ {s} (A : Fin s → Row s) → qpow (ν s) s ℚ.* (det A ℚ.* det A) ≤ qpow (frob A) s
det-bound {s} A = QP.≤-trans
  (QP.≤-trans
    (QP.*-monoˡ-≤-nonNeg (qpow (ν s) s) {{nonNegative (qpow-nonneg (ν-mono {0} {s} ℕ.z≤n) s)}}
      (subst₂ _≤_ refl (norms-qprod A) (HQ.hadamard HQ.projection A)))
    (amgm-ℚ s (λ i → HQ.dot (A i) (A i)) (λ i → dot-nonneg (A i))))
  (QP.≤-reflexive (cong (λ t → qpow t s) (sym (frob-rows A))))
