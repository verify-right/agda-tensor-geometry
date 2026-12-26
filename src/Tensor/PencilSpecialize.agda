{-# OPTIONS --safe --without-K #-}
-- Border rank two for 2 × 2 × 2 tensors from two kinds of evidence.
--
-- A tensor of shape 2 × 2 × 2 is a pencil of 2 × 2 matrices.  Two sources of border
-- decompositions of order h with two terms are available:
--   * an exact decomposition of rank at most 2 (order 0, by `embed`);
--   * a restriction of W (the pencil (I, E₁₂)), whose border decomposition `W-border`
--     has order 1; restriction preserves order and number of terms.
-- `specialize` turns either into an `Approx T h 2`.  The remaining modules of this family
-- produce the evidence for the classical normal forms of a pencil
-- (Landsberg, Tensors: Geometry and Applications, AMS 2012, §10.3, Kronecker normal form).
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Tensor.PencilSpecialize {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P))
  (nontrivial : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)) where

private
  RS = CommutativeRing.commutativeSemiring R
  PS = CommutativeRing.commutativeSemiring P
open import Tensor.Finite RS using (Tensor)
open import Tensor.Restriction RS using (Restricts)
open import Tensor.Degeneration RS PS L using (Approx; embed; restrict)
import Tensor.Decomposition RS as E
open import Tensor.WBorderTwo R P L nontrivial using (shape; W; W-border)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (∃; _,_)

specialize : ∀ {T : Tensor shape} → E.Exact T 2 ⊎ Restricts W T → ∃ λ h → Approx T h 2
specialize (inj₁ e) = 0 , embed e
specialize (inj₂ r) = 1 , restrict r W-border
