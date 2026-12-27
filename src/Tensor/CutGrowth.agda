{-# OPTIONS --safe --without-K #-}
-- Growth bound from Corollary 3.3 (Chen–Yuan, arXiv:2611.28474v2, as reported), conditional on Theorem 3.2.
--
-- Inputs, as named hypotheses (neither is proved in this library):
--   * Theorem 3.2, as a restriction from T to an EPR tensor E_j of size q_j on legs (i, j) for each j ≠ i
--     (m = k−1 such legs), with R_i ≤ ∏ q_j;
--   * a growth law for the EPR tensors: θ^a ≤ F(E_q) whenever 2^a ≤ q.
-- Result. If 2^(a·m) ≤ R_i (a = ⌊log₂ R_i / m⌋), then F(T) ≥ θ^a for every restriction-monotone F.
-- Proof. Corollary 3.3 gives j with R_i ≤ q_j^m; then (2^a)^m ≤ q_j^m, so 2^a ≤ q_j by monotonicity of x ↦ x^m.
module Tensor.CutGrowth where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.MaxFactorBound using (max-factor)
open import Tensor.RestrictionSpectrum

-- m-th power reflects ≤ (m ≥ 1).
root-mono : ∀ m x y → x ^ suc m ≤ y ^ suc m → x ≤ y
root-mono m x y h = ℕP.≮⇒≥ (λ y<x → ℕP.<⇒≱ (ℕP.^-monoˡ-< (suc m) y<x) h)

-- 2^(a·m) ≤ R ≤ q^m  gives  2^a ≤ q.
floor-root : ∀ a m R q → 2 ^ (a * suc m) ≤ R → R ≤ q ^ suc m → 2 ^ a ≤ q
floor-root a m R q h1 h2 = root-mono m (2 ^ a) q
  (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.^-*-assoc 2 a (suc m))) (ℕP.≤-trans h1 h2))

module Growth {A : RestrictionAlgebra} {M : OrderedMonoid} (S : Spectrum A M) where
  open RestrictionAlgebra A
  open OrderedMonoid M
  open Spectrum S

  -- T carries an EPR tensor of size q j on each of the m + 1 pairs, with R ≤ ∏ q (Theorem 3.2).
  cut-growth : ∀ {m} (T : Tensor) (E : (Fin (suc m)) → ℕ → Tensor) (q : Fin (suc m) → ℕ) {R θ a}
    → (∀ j → E j (q j) ≲ T)
    → R ≤ ∏ q
    → (∀ j b n → 2 ^ b ≤ n → θ ^ᵥ b ≤ᵥ F (E j n))
    → 2 ^ (a * suc m) ≤ R
    → θ ^ᵥ a ≤ᵥ F T
  cut-growth {m} T E q {R} {θ} {a} below prod grow floor with max-factor q prod
  ... | j , le = ≤-trans (grow j a (q j) (floor-root a m R (q j) floor le)) (F-mono (below j))
