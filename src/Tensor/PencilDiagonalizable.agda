{-# OPTIONS --safe --without-K #-}
-- The pencil (I, S diag(λ₀,λ₁) S⁻¹) has border rank at most 2, with order 0.
-- The decomposition is `Tensor.PencilExact.diagonalizable-exact`; `specialize` turns it into a
-- border decomposition.
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Tensor.PencilDiagonalizable {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P))
  (nontrivial : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)) where

private
  RS = CommutativeRing.commutativeSemiring R
  PS = CommutativeRing.commutativeSemiring P
open CommutativeRing R using (_≈_; 0#) renaming (Carrier to K)
open import Tensor.Finite RS using (sum)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; I)
open import Tensor.PencilExact RS using (pencil; diagonalizable-exact)
open import Tensor.Degeneration RS PS L using (Approx)
import Tensor.PencilSpecialize R P L nontrivial as Sp
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (inj₁)

diagonalizable-border : (S Sinv : Matrix 2 2) (λs : Fin 2 → K) (B : Matrix 2 2) →
  (∀ j k → sum (λ m → CommutativeRing._*_ R (S j m) (Sinv m k)) ≈ I j k) →
  (∀ j k → B j k ≈ sum (λ m → CommutativeRing._*_ R (S j m) (CommutativeRing._*_ R (λs m) (Sinv m k)))) →
  ∃ λ h → Approx (pencil I B) h 2
diagonalizable-border S Sinv λs B inv spec = Sp.specialize (inj₁ (diagonalizable-exact S Sinv λs B inv spec))
