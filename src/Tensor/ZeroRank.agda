{-# OPTIONS --safe --without-K #-}
-- Zero count of a one-leg map in terms of the rank of its coefficient matrix (d = 1).
--
-- For F : K^n → K^w linear over F_q with coefficient matrix M = `mat F`:
--   Zero F = q^(n ∸ rank M)        (`zero-rank`),
-- i.e. the kernel of M has q^nullity elements (`Tensor.AnalyticBiasRestrict.zero-via-matrix`) and
-- rank + nullity = n (`LinearAlgebra.Elimination`, `Solve.rank-nullity`).
-- Only this one-leg statement is formalised. For a matrix over F_q the bias is q^(-rank).
-- Reference: Lovett, "The analytic rank of tensors and its applications", doi:10.19086/da.8390, Section 2.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.ZeroRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_∸_; _^_; _+_)
open import Data.Nat.Properties using (m+n∸m≡n)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (trans; cong; sym)
open import Tensor.AnalyticBias isField using (Map; Zero)
open import Tensor.AnalyticBiasRestrict isField inverse nontrivial using (mat; zero-via-matrix)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)

nullity-∸ : ∀ {w n} (M : Matrix w n) → Solve.nullity M ≡ n ∸ Solve.rank M
nullity-∸ M = trans (sym (m+n∸m≡n (Solve.rank M) (Solve.nullity M))) (cong (_∸ Solve.rank M) (Solve.rank-nullity M))

zero-rank : ∀ {w n} (F : Map w (n ∷ [])) → Zero F ≡ q ^ (n ∸ Solve.rank (mat F))
zero-rank F = trans (zero-via-matrix F (mat F) (λ _ _ → _≡_.refl)) (cong (q ^_) (nullity-∸ (mat F)))
