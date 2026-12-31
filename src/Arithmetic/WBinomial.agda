{-# OPTIONS --safe --without-K #-}
-- Apply the binomial comparison to the exact restrictions coming
-- from W's border decomposition. All diagonal multiples and catalysts
-- are placed tensors over R. The extension P is used only for W-border.
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Arithmetic.WBinomial {c ℓ} (R P : CommutativeRing c ℓ)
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
open import Tensor.WBorderTwo R P L nontrivial using (W; W-border)
open import Tensor.Reindex S using (restricts-along; []; _∷_)
open import Algebra.BinomialBlock using (cost; binomial-block)
open import Algebra.StrassenPreorder using (pow)
open import Data.Nat.Base using (_*_; _^_)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (∃; _×_)

placed-W : PTensor
placed-W = place W

-- Select entry (1,0,0), valid also in characteristic two.
W-active : placed-W ≳ 𝟙
W-active = restricts-along ((λ _ → suc zero) ∷ ((λ _ → zero) ∷ ((λ _ → zero) ∷ [])))
  (λ _ → CommutativeRing.refl R)

W-row : ∀ i → natT (2 ^ i * cost 1 i) ≳ pow tensorSemiring placed-W i
W-row = border-row W-border

W-block : ∀ n → ∃ λ K → (K ≳ 𝟙) ×
  (((natT 2 ⊗ pow tensorSemiring (natT 2 ⊕ placed-W) n) ⊗ K) ≳
    (pow tensorSemiring (placed-W ⊗ placed-W) n ⊗ K))
W-block = binomial-block tensorSemiring tensorStrassenPreorder zero-least placed-W 1 W-row
