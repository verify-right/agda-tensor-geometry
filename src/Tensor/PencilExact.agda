{-# OPTIONS --safe --without-K #-}
-- Pencils of 2 × 2 matrices as tensors of shape 2 × 2 × 2, and their exact rank-two forms.
--
-- `pencil A B` has first slice A and second slice B: pencil A B (0,j,k) = A j k and
-- pencil A B (1,j,k) = B j k.  The tensor is the family of matrices x·A + y·B.
--
-- Diagonalizable case.  Suppose S·S⁻¹ = I and B = S diag(λ₀,λ₁) S⁻¹.  Then
--   pencil I B = Σ_m (1,λ_m) ⊗ (column m of S) ⊗ (row m of S⁻¹),
-- an exact decomposition with two pure terms: slice 0 is Σ_m S_jm S⁻¹_mk = I_jk and
-- slice 1 is Σ_m λ_m S_jm S⁻¹_mk = B_jk.  Only commutativity and the equation S·S⁻¹ = I are used;
-- the equation S⁻¹·S = I is not needed.
-- Reference for normal forms of pencils: Gantmacher, The Theory of Matrices, vol. 2, Chapter XII
-- (Kronecker normal form of a pencil).
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.PencilExact {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R using (Tensor; _≈ᵗ_; sum; sum-cong-≋)
open import Matrix.Base semiring using (Matrix; I; _·_)
import Tensor.Decomposition R as E
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
open import Tensor.Index using (Shape)

shape : Shape
shape = 2 ∷ 2 ∷ 2 ∷ []

pencil : Matrix 2 2 → Matrix 2 2 → Tensor shape
pencil A B (zero , j , k , tt) = A j k
pencil A B (suc zero , j , k , tt) = B j k

-- Terms m = (1,λ_m) ⊗ S_{·m} ⊗ S⁻¹_{m·}.
spectral : (S Sinv : Matrix 2 2) (λs : Fin 2 → Carrier) → Fin 2 → E.Pure shape
spectral S Sinv λs m = u E.∷ ((λ j → S j m) E.∷ ((λ k → Sinv m k) E.∷ E.[]))
  where
  u : Fin 2 → Carrier
  u zero = 1#
  u (suc zero) = λs m

private
  term : ∀ (a y z : Carrier) → a * (y * (z * 1#)) ≈ y * (a * z)
  term a y z = trans (*-cong refl (*-cong refl (*-identityʳ z))) (x∙yz≈y∙xz a y z)

diagonalizable-exact : (S Sinv : Matrix 2 2) (λs : Fin 2 → Carrier) (B : Matrix 2 2) →
  (∀ j k → sum (λ m → S j m * Sinv m k) ≈ I j k) →
  (∀ j k → B j k ≈ sum (λ m → S j m * (λs m * Sinv m k))) →
  E.Exact (pencil I B) 2
diagonalizable-exact S Sinv λs B inv spec = E.exact (spectral S Sinv λs) λ
  { (zero , j , k , tt) → trans (sum-cong-≋ {2} (λ m → trans (term 1# (S j m) (Sinv m k)) (*-cong refl (*-identityˡ _)))) (inv j k)
  ; (suc zero , j , k , tt) → trans (sum-cong-≋ {2} (λ m → term (λs m) (S j m) (Sinv m k))) (sym (spec j k)) }
