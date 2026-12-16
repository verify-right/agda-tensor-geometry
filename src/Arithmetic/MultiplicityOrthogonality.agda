{-# OPTIONS --safe --without-K #-}
-- Orthogonality half of Theorem 5.6 of Camps Moreno et al., "Duals of multiplicity codes" (Des. Codes Cryptogr. 94:81 (2026),
-- https://doi.org/10.1007/s10623-026-01812-2), one variable, over any commutative ring.
-- Setting: nodes a_a (a : Fin s), multiplicity r, D = s·r, jet_a^n P = coeff (taylor a P) n (Hasse derivative).
-- Assumption `top`: weights λ a n with  coeff P (D−1) = Σ_a Σ_{n<r} λ a n · jet_a^n P  for every P with Lt D P.
-- Such λ exist when the jet map is invertible (the top row of the inverse of `Arithmetic.HermiteMatrix`).
-- Theorem `orthogonal`: if deg f < k and deg g < D − k (1 ≤ k ≤ D), then
--     Σ_a Σ_{n<r} λ a n · Σ_{i≤n} jet_a^i f · jet_a^{n−i} g = 0,
-- i.e. the jet vector of f is orthogonal to (Σ_j M_a(i,j) jet_a^j g)_{a,i} with M_a(i,j) = λ_a(i+j) (Leibniz rule).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.MultiplicityOrthogonality {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; coeff; _*ₚ_; at)
open import Polynomial.ListTaylor R using (taylor; plus; compose-*)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Polynomial.BoundedSum R using (sumN)
open import Data.Fin.Base using (Fin; toℕ)
open import Polynomial.CauchyProduct R using (coeff-*; coeff-*-zero)
import Level
import Relation.Binary.PropositionalEquality as ≡
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _≤_)
import Data.Nat.Properties as NP
open CommutativeRing R using (semiring; Carrier; _*_; 0#; _≈_; refl; sym; trans; zeroʳ)
  renaming (*-cong to *ᴿ-cong)

open import Matrix.Base semiring using (sum; sum-cong-≋)

module _ (s r : ℕ) (node : Fin s → Carrier) (λ′ : Fin s → Fin r → Carrier) where

  D = s ℕ.* r

  jet : Fin s → ℕ → Poly → Carrier
  jet a n P = coeff (taylor (node a) P) n

  Λ : Poly → Carrier
  Λ P = sum {s} (λ a → sum {r} (λ n → λ′ a n * jet a (toℕ n) P))

  Top : Set (c Level.⊔ ℓ)
  Top = ∀ P → Lt D P → coeff P (D ∸ 1) ≈ Λ P

  -- Leibniz rule for Hasse derivatives.
  leibniz : ∀ a n f g → jet a n (f *ₚ g) ≈ sumN (suc n) (λ i → jet a i f * jet a (n ∸ i) g)
  leibniz a n f g = trans (at (compose-* f g (plus (node a))) n) (coeff-* (taylor (node a) f) (taylor (node a) g) n)

  orthogonal : Top → ∀ k f g → 1 ≤ k → k ≤ D → Lt k f → Lt (D ∸ k) g →
    sum {s} (λ a → sum {r} (λ n → λ′ a n * sumN (suc (toℕ n)) (λ i → jet a i f * jet a (toℕ n ∸ i) g))) ≈ 0#
  orthogonal top k f g 1≤k k≤D lf lg = trans (sum-cong-≋ {s} (λ a → sum-cong-≋ {r} (λ n → *ᴿ-cong refl (sym (leibniz a (toℕ n) f g)))))
    (trans (sym (top (f *ₚ g) ltD)) (coeff-*-zero f g lf lg (D ∸ 1) (deg (D ∸ 1) D≤suc)))
    where
    deg : ∀ t → D ≤ suc t → k ℕ.+ (D ∸ k) ≤ suc t
    deg t le = ≡.subst (_≤ suc t) (≡.sym (NP.m+[n∸m]≡n k≤D)) le
    D≤suc : D ≤ suc (D ∸ 1)
    D≤suc = pos D (NP.≤-trans 1≤k k≤D)
      where
      pos : ∀ n → 1 ≤ n → n ≤ suc (n ∸ 1)
      pos (suc n) _ = NP.≤-refl
    ltD : Lt D (f *ₚ g)
    ltD t D≤t = coeff-*-zero f g lf lg t (deg t (NP.≤-step D≤t))
