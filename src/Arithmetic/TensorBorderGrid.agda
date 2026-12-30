{-# OPTIONS --safe --without-K #-}
-- A single border decomposition with two terms suffices for all
-- block comparisons. This route uses a single exact restriction row
-- at each block length, independently of binomial transport.
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Arithmetic.TensorBorderGrid {c ℓ} (R P : CommutativeRing c ℓ)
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
open import Tensor.Finite S using (Tensor)
open import Tensor.Degeneration S T L using (Approx)
open import Tensor.WBorderTwo R P L nontrivial using (W; W-border)
open import Arithmetic.WBinomial R P L nontrivial using (placed-W; W-active)
open import Algebra.BinomialGrid using (grid-block)
open import Algebra.StrassenPreorder using (pow)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (∃; _×_)

private
  Block : PTensor → _
  Block X = ∀ n → ∃ λ K → (K ≳ 𝟙) ×
    (((natT 2 ⊗ pow tensorSemiring (natT 2 ⊕ X) n) ⊗ K) ≳
      (pow tensorSemiring (X ⊗ X) n ⊗ K))

border-block : ∀ {a b d h} {Y : Tensor (a ∷ b ∷ d ∷ [])} →
  Approx Y h 2 → place Y ≳ 𝟙 → Block (place Y)
border-block {h = h} {Y} ap active =
  grid-block tensorSemiring tensorStrassenPreorder zero-least (place Y)
    active h (border-row ap)

W-grid : Block placed-W
W-grid = border-block {Y = W} W-border W-active
