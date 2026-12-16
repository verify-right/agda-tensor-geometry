{-# OPTIONS --safe --without-K #-}
-- The Hankel matrix of a sequence μ with μ n = 0 for n < m and μ m = 1, on Fin (m + 1):  H e f = μ (e + f).
-- Reversing the columns (R e f = I e (opposite f), an involutive permutation matrix) gives the unit lower-triangular matrix
-- K = H·R,  K e f = μ (e + m − f).  Results, for the data of `LinearAlgebra.TensorDuality`:
--   `K≋HR`, `K-triangular`, `K-diagonal` (diagonal blocks injective), `R-sparse` (R e f = 0 unless e + f = m),
--   `KG` (a right inverse G = R·G_H of K, where H·G_H = I by the descending substitution of `Polynomial.AntiTriangularSolve`).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.HankelAntiTriangular {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; zeroˡ; zeroʳ; *-identityˡ; +-identityʳ; *-comm)
  renaming (*-cong to *-cong; +-cong to +-cong′)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityʳ; delta-right)
open import Polynomial.AntiTriangularSolve R using (solve)
open import Polynomial.MonomialExpansion R using (kron; kron-refl; kron-neq)
open import Finite.BoundedSumFin R using (sumN-fin)
open import Polynomial.BoundedSum R using (sumN)
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; opposite)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡

sum-zeros : ∀ {k} (g : Fin k → Carrier) → (∀ i → g i ≈ 0#) → sum g ≈ 0#
sum-zeros {zero} g z = refl
sum-zeros {suc k} g z = trans (+-cong′ (z Fin.zero) (sum-zeros (λ i → g (Fin.suc i)) (λ i → z (Fin.suc i)))) (+-identityʳ 0#)

-- Σ over Fin with a single non-zero term.
sum-single : ∀ {n} (f : Fin n → Carrier) q → (∀ q′ → q′ ≡.≢ q → f q′ ≈ 0#) → sum f ≈ f q
sum-single {suc n} f Fin.zero off = trans (+-cong′ refl (sum-zeros (λ i → f (Fin.suc i)) (λ i → off (Fin.suc i) (λ ())))) (+-identityʳ _)
sum-single {suc n} f (Fin.suc q) off = trans (+-cong′ (off Fin.zero (λ ())) (sum-single (λ i → f (Fin.suc i)) q (λ q′ ne → off (Fin.suc q′) (λ eq → ne (FP.suc-injective eq)))))
  (CommutativeRing.+-identityˡ R _)

I-diag : ∀ {n} (j : Fin n) → I j j ≈ 1#
I-diag Fin.zero = refl
I-diag (Fin.suc j) = I-diag j

I-off : ∀ {n} (j e : Fin n) → (j ≡.≡ e → ⊥) → I j e ≈ 0#
I-off Fin.zero Fin.zero ne = ⊥-elim (ne ≡.refl)
I-off Fin.zero (Fin.suc e) ne = refl
I-off (Fin.suc j) Fin.zero ne = refl
I-off (Fin.suc j) (Fin.suc e) ne = I-off j e (λ eq → ne (≡.cong Fin.suc eq))

I-kron : ∀ {n} (j e : Fin n) → I j e ≈ kron (toℕ j) (toℕ e)
I-kron j e with j FP.≟ e
... | yes ≡.refl = trans (I-diag j) (sym (kron-refl (toℕ j)))
... | no ne = trans (I-off j e ne) (sym (kron-neq (toℕ j) (toℕ e) (λ eq → ne (FP.toℕ-injective eq))))

module _ (m : ℕ) (μ : ℕ → Carrier) (μ0 : ∀ n → n < m → μ n ≈ 0#) (μ1 : μ m ≈ 1#) where

  D = suc m

  H : Matrix D D
  H e f = μ (toℕ e ℕ.+ toℕ f)

  Rv : Matrix D D
  Rv e f = I e (opposite f)

  K : Matrix D D
  K e f = H e (opposite f)

  K≋HR : K ≋ H · Rv
  K≋HR e f = sym (delta-right (opposite f) (λ g → H e g))

  e+opp : ∀ f → toℕ f ℕ.+ toℕ (opposite f) ≡.≡ m
  e+opp f = ≡.trans (≡.cong (toℕ f ℕ.+_) (FP.opposite-prop f)) (NP.m+[n∸m]≡n (NP.≤-pred (FP.toℕ<n f)))

  R-sparse : ∀ e f → toℕ e ℕ.+ toℕ f ≡.≢ m → Rv e f ≈ 0#
  R-sparse e f ne = I-off e (opposite f) (λ eq → ne (≡.trans (≡.cong (ℕ._+ toℕ f) (≡.cong toℕ eq)) (≡.trans (NP.+-comm (toℕ (opposite f)) (toℕ f)) (e+opp f))))

  K-triangular : Triangular K toℕ
  K-triangular e f lt = μ0 _ (≡.subst (toℕ e ℕ.+ toℕ (opposite f) <_) (e+opp f) (NP.+-monoˡ-< (toℕ (opposite f)) lt))

  K-diag-entry : ∀ q → K q q ≈ 1#
  K-diag-entry q = trans (CommutativeRing.reflexive R (≡.cong μ (e+opp q))) μ1

  K-diagonal : ∀ L → DiagonalInjective K toℕ L
  K-diagonal L w off rows q with toℕ q NP.≟ L
  ... | no ne = off q ne
  ... | yes eq = trans (sym (*-identityˡ _)) (trans (*-cong (sym (K-diag-entry q)) refl)
      (trans (sym (sum-single (λ q′ → K q q′ * w q′) q (λ q′ ne′ → trans (*-cong refl (off q′ (λ eq′ → ne′ (FP.toℕ-injective (≡.trans eq′ (≡.sym eq)))))) (zeroʳ _)))) (rows q eq)))

  -- Right inverse of H from the descending substitution: column f solves  Σ_j g_j μ(e + j) = [e = f].
  sol : ∀ (f : Fin D) → Σ (ℕ → Carrier) (λ g → ∀ e → 0 ≤ e → e < 0 ℕ.+ D → sumN D (λ j → g j * μ (e ℕ.+ j)) ≈ kron e (toℕ f))
  sol f = solve μ (λ e → kron e (toℕ f)) 0 D m ≡.refl μ0 μ1

  G-H : Matrix D D
  G-H j f = proj₁ (sol f) (toℕ j)

  HG : H · G-H ≋ I
  HG e f = trans (sum-cong-≋ {D} (λ j → *-comm (H e j) (G-H j f)))
    (trans (sym (sumN-fin D (λ j → proj₁ (sol f) j * μ (toℕ e ℕ.+ j))))
      (trans (proj₂ (sol f) (toℕ e) ℕ.z≤n (FP.toℕ<n e)) (sym (I-kron e f))))

  RR : Rv · Rv ≋ I
  RR e g = trans (delta-right (opposite g) (λ l → I e (opposite l))) (CommutativeRing.reflexive R (≡.cong (I e) (FP.opposite-involutive g)))

  G : Matrix D D
  G = Rv · G-H

  KRv : K · Rv ≋ H
  KRv = ≋-trans {D} {D} (·-cong {D} {D} {D} {K} {H · Rv} {Rv} {Rv} K≋HR (≋-refl {D} {D} {Rv}))
    (≋-trans {D} {D} (·-assoc H Rv Rv) (≋-trans {D} {D} (·-cong {D} {D} {D} {H} {H} {Rv · Rv} {I} (≋-refl {D} {D} {H}) RR) (·-identityʳ H)))

  KG : K · G ≋ I
  KG = ≋-trans {D} {D} (≋-sym {D} {D} (·-assoc K Rv G-H))
    (≋-trans {D} {D} (·-cong {D} {D} {D} {K · Rv} {H} {G-H} {G-H} KRv (≋-refl {D} {D} {G-H})) HG)
