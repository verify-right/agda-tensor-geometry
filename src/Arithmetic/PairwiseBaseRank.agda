{-# OPTIONS --safe --without-K #-}
-- Over a finite field the pivot count of Arithmetic.PairwiseBase is the rank of the flattening of a two-leg tensor.
--
-- `pivotCount-rank`: rank (flat (lift3 T)) = pivotCount T, where `flat` is the matrix of Arithmetic.GreedyRankBridge
-- (one row per column of T) and `rank` is `LinearAlgebra.Elimination.Solve.rank`.  With `base2` this gives
-- `base2-rank`: T ≳ ⟨q⟩ for q = rank of the flattening.  The restriction to Fin q is only because
-- `Solve.rank` is defined for finite fields; Arithmetic.PairwiseBase states the count for any field with decidable
-- equality and inverses.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.PairwiseBaseRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Data.Fin.Base using (zero)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as ≡
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; module Solve)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring Field) using (Restricts)
open import Tensor.EPRPair (CommutativeRing.commutativeSemiring Field) using (EPRPair)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → x ⊗ y ≡ 𝟙
  inv′ {x} nz = inverse x nz

open import Arithmetic.PairwiseBase Field _≟_ inv′ using (lift3; pivotCount; base2)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (rk)
open import Arithmetic.GreedyRankBridge isField inverse nontrivial using (flat; rank-flat)

pivotCount-rank : ∀ {d₁ d₂} (T : Tensor (d₁ ∷ d₂ ∷ [])) → Solve.rank (flat (lift3 T)) ≡ pivotCount T
pivotCount-rank T = ≡.trans (rank-flat (lift3 T)) (ℕP.+-identityʳ (rk (lift3 T) zero))

base2-rank : ∀ {d₁ d₂} (T : Tensor (d₁ ∷ d₂ ∷ [])) →
             Σ ℕ λ r → Solve.rank (flat (lift3 T)) ≡ r × Restricts T (EPRPair 2 0 1 r)
base2-rank T = pivotCount T , pivotCount-rank T , base2 T
