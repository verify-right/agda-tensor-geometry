{-# OPTIONS --safe --without-K #-}
-- Division by X^h in R[X] for a commutative ring R.
--
-- Let p ∈ R[X] (a `Polynomial.ListRing` list, lowest degree first). The residual of p at h is `drop h p`. Results:
--   * `residual-coeff`: coefficient j of the residual is coefficient h + j of p (no assumptions);
--   * `residual-degree`: if coefficients of p vanish from index h + suc D, the residual satisfies `Lt (suc D)`;
--   * `residual-constant`: the constant term (`Arithmetic.PolynomialShift.ev0`) of the residual is coefficient h of p;
--   * `residual-shift`: if the coefficients of p below h vanish, p ≈ₚ replicate h 0# ++ residual h p,
--     that is p = X^h · residual in R[X].
-- Each result uses only the assumption it needs. This is the shifted-residual input of Eto's rational Bini step
-- (`Arithmetic.RationalBini.rational-bini`): a family of degree at most D whose constant term is the target, shifted by
-- h zero coefficients. Eto's Theorem 7.8 uses a related degree cutoff; the residual identity itself is the standard
-- division by X^h in R[X].
-- Reuses: `Polynomial.ListRing` (coefficients, `_≈ₚ_`), `Polynomial.UnitNodeVanishing.Lt`, `Arithmetic.PolynomialShift.ev0`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareResidual {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; coeff; _≈ₚ_; coeffs)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Arithmetic.PolynomialShift R using (ev0)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using ([]; _∷_; _++_; replicate; drop)
import Relation.Binary.PropositionalEquality as ≡
open CommutativeRing R using (0#; _≈_; refl; sym; trans; reflexive)

-- The coefficients of p below h vanish.
Below : ℕ → Poly → Set ℓ
Below h p = ∀ i → i < h → coeff p i ≈ 0#

residual : ℕ → Poly → Poly
residual = drop

residual-coeff : ∀ h p j → coeff (residual h p) j ≈ coeff p (h + j)
residual-coeff zero    p       j = refl
residual-coeff (suc h) []      j = refl
residual-coeff (suc h) (a ∷ p) j = residual-coeff h p j

residual-degree : ∀ h D p → Lt (h + suc D) p → Lt (suc D) (residual h p)
residual-degree h D p lt i D<i = trans (residual-coeff h p i) (lt (h + i) (NP.+-monoʳ-≤ h D<i))

residual-constant : ∀ h p → ev0 (residual h p) ≈ coeff p h
residual-constant h p = trans (residual-coeff h p 0) (reflexive (≡.cong (coeff p) (NP.+-identityʳ h)))

private
  pad-zero : ∀ h n → coeff (replicate h 0# ++ []) n ≈ 0#
  pad-zero zero    n       = refl
  pad-zero (suc h) zero    = refl
  pad-zero (suc h) (suc n) = pad-zero h n

  shift-at : ∀ h p → Below h p → ∀ n → coeff p n ≈ coeff (replicate h 0# ++ residual h p) n
  shift-at zero    p       low n       = refl
  shift-at (suc h) []      low zero    = refl
  shift-at (suc h) []      low (suc n) = sym (pad-zero h n)
  shift-at (suc h) (a ∷ p) low zero    = low 0 (s≤s z≤n)
  shift-at (suc h) (a ∷ p) low (suc n) = shift-at h p (λ i i<h → low (suc i) (s≤s i<h)) n

residual-shift : ∀ h p → Below h p → p ≈ₚ replicate h 0# ++ residual h p
residual-shift h p low = coeffs (shift-at h p low)
