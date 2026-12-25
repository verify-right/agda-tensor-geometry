{-# OPTIONS --safe --without-K #-}
-- Flattening ranks of the zero tensor and of the unit tensor.
--
-- The zero tensor has flattening rank 0 across every cut (`rank-flatten-zero`): it has the empty cut
-- factorization.  The unit tensor ⟨1⟩, the tensor of the empty shape with value 1, flattens to the 1 × 1
-- matrix (1), of rank 1 (`rank-flatten-unit`).  Together with `Tensor.CutFlattenSum.rank-flatten-direct`,
-- `Tensor.CutFlattenEquality.rank-flatten-kronCut-≡` and `Tensor.CutFlattenMono.rank-flatten-mono` these
-- are the values of the flattening point on 0 and 1 (Strassen 1988, §2;
-- https://doi.org/10.1515/crll.1988.384.102).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutFlattenUnit {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (zero; suc; _≤_; z≤n)
open import Data.Nat.Properties using (n≤0⇒n≡0)
open import Data.Fin.Base using (zero)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _++_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; rank-flatten-≤)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Field) using (factor)

zeroT : ∀ {ds} → Tensor ds
zeroT _ = 𝟘

unitT : Tensor []
unitT _ = 𝟙

rank-flatten-zero : ∀ ds es → Solve.rank (flatten {ds} {es} (zeroT {ds ++ es})) ≡ 0
rank-flatten-zero ds es = n≤0⇒n≡0 (rank-flatten-≤ {ds} {es} {0} (factor (λ ()) (λ ()) (λ _ → refl)))

rank-flatten-unit : Solve.rank (flatten {[]} {[]} unitT) ≡ 1
rank-flatten-unit = trans (rank-cong {X = flatten {[]} {[]} unitT} {Y = Id 1} (λ { zero zero → refl })) (rank-identity 1)
