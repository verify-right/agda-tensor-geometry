{-# OPTIONS --safe --without-K #-}
-- Bracket (determinant-product) tensors are SL-invariant.
--
-- For a permutation p of the d = k·a positions, the bracket tensor
--     Δ_p(w) = Δ_a^{⊗k}(p·w) = ∏_{blocks} ε(letters of w at the positions of the block)
-- is the Specht vector of the tableau whose columns are the blocks p(1..a), p(a+1..2a), … up to
-- the sign of sorting each block (`Tensor.SpechtColumns.tableau-vector`). Because the action
-- g^{⊗d} commutes with position permutations (`Tensor.WordCovariance.act-power-act`) and
-- multiplies Δ_a^{⊗k} by det(g)^k (`Tensor.DeterminantTensorPower.covariance-Δpow`):
--   * `bracket-covariant`: g^{⊗d} Δ_p = det(g)^k · Δ_p for every integer matrix g;
--   * `bracket-fixed`:     g^{⊗d} Δ_p = Δ_p for g ∈ SL_a (det g = 1).
-- Both are proved for integer matrices; the argument uses no division, so no characteristic
-- assumption enters. Other coefficient rings are not formalized in this development.
-- The converse (every SL-fixed tensor is a combination of brackets, the first fundamental theorem
-- for SL) is not proved here.
-- Source: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here);
-- the bracket form of invariants is classical, see Weyl, The Classical Groups, Ch. II.
module Tensor.BracketInvariant where

open import Data.Nat.Base as ℕ using (ℕ; _*_)
open import Data.Integer.Base as ZB using (ℤ)
import Data.Integer.Properties as Z
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Matrix.Base R.semiring using (Matrix)
open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.DeterminantTensor using (act-power)
open import Tensor.DeterminantTensorPower using (Δpow; powZ)
open import Tensor.WordCovariance using (act-power-act)
open import Tensor.SLAction using (SL; Δpow-fixed)
open import Tensor.DeterminantTensorPower using (covariance-Δpow)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

-- Δ_p = Δ_a^{⊗k} ∘ (p·)
bracket : ∀ a k → Perm (k * a) → Word a (k * a) → ℤ
bracket a k p w = Δpow a k (act p w)

bracket-covariant : ∀ {a} (g : Matrix a a) k (p : Perm (k * a)) (w : Word a (k * a)) →
  act-power g (bracket a k p) w ≡ bracket a k p w ⊗ powZ (det g) k
bracket-covariant {a} g k p w = trans (act-power-act g p (Δpow a k) w) (covariance-Δpow g k (act p w))

bracket-fixed : ∀ {a} k (g : SL a) (p : Perm (k * a)) (w : Word a (k * a)) →
  act-power (proj₁ g) (bracket a k p) w ≡ bracket a k p w
bracket-fixed {a} k g p w = trans (act-power-act (proj₁ g) p (Δpow a k) w) (Δpow-fixed k g (act p w))
