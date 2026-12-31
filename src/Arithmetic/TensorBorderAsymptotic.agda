{-# OPTIONS --safe --without-K #-}
-- Eliminate both catalyst and factor two from the block comparisons.
-- Binomial transport works for any two-term border decomposition.
-- For an active tensor, the grid proof needs only one power row per block.
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Arithmetic.TensorBorderAsymptotic {c ℓ} (R P : CommutativeRing c ℓ)
    (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R)
      (CommutativeRing.commutativeSemiring P))
    (nontrivial : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)) where

private
  S = CommutativeRing.commutativeSemiring R
  T = CommutativeRing.commutativeSemiring P
open import Arithmetic.TensorRestrictionSemiring S 3 using (PTensor; _≳_; _⊗_; _⊕_; 𝟙; tensorSemiring)
open import Arithmetic.TensorStrassenNat S using (natT)
open import Arithmetic.TensorStrassen R nontrivial using (tensorStrassenPreorder; zero-least)
open import Arithmetic.TensorBorderRows S T L using (place; border-row)
open import Arithmetic.WBinomial R P L nontrivial using (placed-W; W-row; W-active)
open import Tensor.WBorderTwo R P L nontrivial using (W-border)
open import Tensor.Finite S using (Tensor)
open import Tensor.Degeneration S T L using (Approx)
open import Algebra.BinomialAsymptotic using (grid-limit; transport-limit)
open import Algebra.AsymptoticComparison using (AsymptoticLe)
open import Algebra.StrassenPreorder using (IsStrassenPreorder)
open import Data.List.Base using ([]; _∷_)

private
  open IsStrassenPreorder tensorStrassenPreorder using (isPreorder; mul-mono)
  _≲ₐ_ = AsymptoticLe tensorSemiring isPreorder mul-mono

module _ {a b d h} {Y : Tensor (a ∷ b ∷ d ∷ [])} (ap : Approx Y h 2) where
  private X = place Y

  binomial-asymptotic : (X ⊗ X) ≲ₐ (natT 2 ⊕ X)
  binomial-asymptotic = transport-limit tensorSemiring tensorStrassenPreorder
    zero-least X h (border-row {T = Y} ap)

  grid-asymptotic : X ≳ 𝟙 → (X ⊗ X) ≲ₐ (natT 2 ⊕ X)
  grid-asymptotic = grid-limit tensorSemiring tensorStrassenPreorder
    zero-least X h (border-row {T = Y} ap)

W-asymptotic : (placed-W ⊗ placed-W) ≲ₐ (natT 2 ⊕ placed-W)
W-asymptotic = grid-limit tensorSemiring tensorStrassenPreorder
  zero-least placed-W 1 W-row W-active

-- Regression: the binomial transport route gives the same comparison for W
-- from the border decomposition alone, without the activity row.
W-transport : (placed-W ⊗ placed-W) ≲ₐ (natT 2 ⊕ placed-W)
W-transport = binomial-asymptotic W-border
