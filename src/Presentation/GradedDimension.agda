{-# OPTIONS --safe --without-K #-}
-- Dimension of a kernel-presented subspace splits along any linear map π:
--     dim ker H = dim π(ker H) + dim (ker H ∩ ker π).
-- Here dim ker H = nullity H, dim π(ker H) = rank (π·K_H) (`Presentation.KernelRestriction`), and
-- ker H ∩ ker π = ker [H; π]. For a coordinate projection π onto grade i, this is the telescoping step
--     dim (S ∩ F≥i) = dim gr_i S + dim (S ∩ F≥i+1)
-- behind `length_associatedGraded` in Alpöge, `RationalAbc/LocalEstimate/BlockDiagonal.lean`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.GradedDimension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_+_)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)
open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial using (stack)
open import Presentation.KernelRestriction isField inverse nontrivial using (stack-nullity)

module _ {m s n : ℕ} (H : Matrix m n) (π : Matrix s n) where

  split-dimension : Solve.nullity H ≡ Solve.rank (π ∙ K H) + Solve.nullity (stack H π)
  split-dimension = trans (sym (Solve.rank-nullity (π ∙ K H)))
    (cong (Solve.rank (π ∙ K H) +_) (sym (stack-nullity H π)))
