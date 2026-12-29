{-# OPTIONS --safe --without-K #-}
-- A square integer matrix whose columns lie, after a common nonzero scaling, in the integer span of
-- fewer vectors than its size has determinant zero.
--
-- Statement (`span-det-zero`): let M be (k+1)×(k+1), U a (k+1)×k matrix, C a k×(k+1) matrix and Δ ≠ 0
-- with Δ·M = U·C (entrywise, with the sum over Fin k written `wsum`). Then det M = 0.
-- Proof: pad U with a zero first column and C with a zero first row to square matrices U′, C′. Then
-- U′·C′ = (Δ·I)·M, so by `det-mul` and `det-scalar` Δ^{k+1}·det M = det U′ · det C′. The first-row
-- Laplace expansion gives det C′ = 0, and ℤ has no zero divisors.
-- Source: elementary (rank of a product of a (k+1)×k and a k×(k+1) matrix is at most k); this is the
-- case of `Matrix.CauchyBinet` with more rows than inner dimension, proved here without subsets.
module Arithmetic.RankDeficientDeterminant where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
  using (Matrix; _·_; I; delta-left; sum; sum-cong-≋; sum-zero)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; det-cong)
open import Matrix.LaplaceFirstRow ZP.+-*-commutativeRing using (det-first-row; minor; ep)
open import Arithmetic.WeightedBasis using (det-scalar; pow)
open import Arithmetic.PrefixValuationBound using (wsum)

sum≡wsum : ∀ {k} (f : Fin k → ℤ) → sum f ≡ wsum f
sum≡wsum {zero} f = refl
sum≡wsum {suc k} f = cong (λ t → f fz ℤ.+ t) (sum≡wsum (λ y → f (fs y)))

-- A matrix with zero first row has determinant zero.
det-zero-row : ∀ {n} (X : Matrix (suc n) (suc n)) → (∀ j → X fz j ≡ + 0) → det X ≡ + 0
det-zero-row {n} X z = trans (det-first-row X)
  (trans (sum-cong-≋ {suc n} (λ a → trans (cong (λ t → ep (toℕ a) ℤ.* (t ℤ.* det (minor a X))) (z a)) (zr (ep (toℕ a)) (det (minor a X)))))
         (sum-zero (suc n)))
  where zr : ∀ e d → e ℤ.* (+ 0 ℤ.* d) ≡ + 0
        zr = solve-∀

pow-nz : ∀ k {Δ} → Δ ≢ + 0 → pow Δ k ≢ + 0
pow-nz zero _ ()
pow-nz (suc k) {Δ} nz e with ZP.i*j≡0⇒i≡0∨j≡0 Δ e
... | inj₁ z = nz z
... | inj₂ z = pow-nz k nz z

-- Padding: a zero first column on U, a zero first row on C.
padU : ∀ {k} → Matrix (suc k) k → Matrix (suc k) (suc k)
padU U a fz = + 0
padU U a (fs b) = U a b

padC : ∀ {k} → Matrix k (suc k) → Matrix (suc k) (suc k)
padC C fz q = + 0
padC C (fs b) q = C b q

scaleI : ∀ {n} → ℤ → Matrix n n
scaleI d i j = d ℤ.* I i j

ΔM : ∀ {n p} (Δ : ℤ) (M : Matrix n p) a q → (scaleI Δ · M) a q ≡ Δ ℤ.* M a q
ΔM {n} {p} Δ M a q = trans (sum-cong-≋ {n} (λ l → sw Δ (I a l) (M l q))) (delta-left a (λ l → Δ ℤ.* M l q))
  where sw : ∀ d i m → (d ℤ.* i) ℤ.* m ≡ i ℤ.* (d ℤ.* m)
        sw = solve-∀

UC : ∀ {k} (U : Matrix (suc k) k) (C : Matrix k (suc k)) a q →
  (padU U · padC C) a q ≡ wsum (λ b → U a b ℤ.* C b q)
UC U C a q = trans (cong (λ t → t ℤ.+ sum (λ b → U a b ℤ.* C b q)) (ZP.*-zeroˡ (+ 0)))
               (trans (ZP.+-identityˡ _) (sum≡wsum (λ b → U a b ℤ.* C b q)))

det-padded : ∀ {k} (U : Matrix (suc k) k) (C : Matrix k (suc k)) → det (padU U · padC C) ≡ + 0
det-padded U C = trans (det-mul (padU U) (padC C))
  (trans (cong (det (padU U) ℤ.*_) (det-zero-row (padC C) (λ j → refl))) (ZP.*-zeroʳ (det (padU U))))

total : ∀ {k} (M : Matrix (suc k) (suc k)) (U : Matrix (suc k) k) (C : Matrix k (suc k)) (Δ : ℤ) →
  (∀ a q → Δ ℤ.* M a q ≡ wsum (λ b → U a b ℤ.* C b q)) → pow Δ (suc k) ℤ.* det M ≡ + 0
total {k} M U C Δ h = trans (cong (λ t → t ℤ.* det M) (sym (det-scalar (suc k) Δ)))
  (trans (sym (det-mul (scaleI Δ) M)) (trans eqM (det-padded U C)))
  where eqM : det (scaleI Δ · M) ≡ det (padU U · padC C)
        eqM = det-cong {M = scaleI Δ · M} {N = padU U · padC C} (λ a q → trans (ΔM Δ M a q) (trans (h a q) (sym (UC U C a q))))

cancel : ∀ {k} (M : ℤ) (Δ : ℤ) → Δ ≢ + 0 → pow Δ k ℤ.* M ≡ + 0 → M ≡ + 0
cancel {k} M Δ nz e = case (ZP.i*j≡0⇒i≡0∨j≡0 (pow Δ k) e) (λ z → ⊥-elim (pow-nz k nz z)) (λ z → z)
  where case : ∀ {A B C : Set} → A ⊎ B → (A → C) → (B → C) → C
        case (inj₁ a) f g = f a
        case (inj₂ b) f g = g b

span-det-zero : ∀ {k} (M : Matrix (suc k) (suc k)) (U : Matrix (suc k) k) (C : Matrix k (suc k)) (Δ : ℤ) → Δ ≢ + 0 →
  (∀ a q → Δ ℤ.* M a q ≡ wsum (λ b → U a b ℤ.* C b q)) → det M ≡ + 0
span-det-zero {k} M U C Δ nz h = cancel {suc k} (det M) Δ nz (total M U C Δ h)
