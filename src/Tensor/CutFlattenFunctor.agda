{-# OPTIONS --safe --without-K #-}
-- Flattening across a cut respects restriction, ⊕ and ⊗, up to matrix equivalence, over a field.
--
-- Matrix equivalence is mutual restriction `_≼_` (Tensor.CutSpectrum): A ≼ B when A ≈ L·B·R.  Over a field,
-- A ≼ B and B ≼ A hold exactly when rank A = rank B (`from-rank`), that is, when A and B differ by invertible row
-- and column operations; the block-diagonal and Kronecker matrices below are reached from the flattenings by
-- such operations (they agree entrywise after the index maps σ, τ of `Tensor.CutFlattenProduct` and the
-- block selections of `Tensor.CutFlattenSum`).
--   flatten-restricts : CutRestricts S T → flatten T ≼ flatten S
--   flatten-direct≃   : flatten (direct …) ≃ diag (flatten T) (flatten U)    -- ≃ is ≼ in both directions
--   flatten-kronCut≃  : flatten (kronCut …) ≃ flatten S ⊗ flatten S′
-- Each follows from the rank law already proved for it (`rank-flatten-mono`, `rank-flatten-direct`,
-- `rank-flatten-kronCut-≡`) and `from-rank`.  These are therefore equivalences, not explicit permutation matrices.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutFlattenFunctor {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using () renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; trans; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.KroneckerRank isField inverse nontrivial using (kronecker-rank)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring (record { isCommutativeRing = isField })) as KR
open import Tensor.Legwise using (Zip; leg)
import Tensor.Legwise
open import Tensor.CutSpectrum isField inverse nontrivial using (_≼_; from-rank; diag; rank-diag)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)
open import Tensor.CutFlattenMono isField inverse nontrivial using (rank-flatten-mono)
open import Tensor.CutFlattenEquality isField inverse nontrivial using (rank-flatten-kronCut-≡)
open import Tensor.CutFlattenSum isField inverse nontrivial using (zip-++; rank-flatten-direct)
private
  S = CommutativeRing.commutativeSemiring (record { isCommutativeRing = isField })
open import Tensor.Finite S using (Tensor)
open import Tensor.CutRank S using (CutRestricts)
open import Tensor.CutRankProduct S using (kronCut)
open Tensor.Legwise.Ops S using (direct)

infix 4 _≃_
_≃_ : ∀ {m n m′ n′} → Matrix m n → Matrix m′ n′ → Set
A ≃ B = A ≼ B × B ≼ A

≃-from-rank : ∀ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) → Solve.rank A ≡ Solve.rank B → A ≃ B
≃-from-rank A B e = from-rank A B (subst (Solve.rank A Data.Nat.Base.≤_) e (≤-refl)) ,
  from-rank B A (≤-reflexive (sym e))

-- Restriction.
flatten-restricts : ∀ {ds es ds′ es′} {T : Tensor (ds ++ es)} {U : Tensor (ds′ ++ es′)} →
  CutRestricts {ds} {es} {ds′} {es′} T U → flatten {ds′} {es′} U ≼ flatten {ds} {es} T
flatten-restricts {ds} {es} {ds′} {es′} {T} {U} r =
  from-rank (flatten {ds′} {es′} U) (flatten {ds} {es} T) (rank-flatten-mono r)

-- Direct sum.
module _ {d e d′ e′ ds ds′ fs es es′ gs}
  (zl : Zip _+ₙ_ ds ds′ fs) (zr : Zip _+ₙ_ es es′ gs)
  (T : Tensor (d ∷ ds ++ d′ ∷ es)) (U : Tensor (e ∷ ds′ ++ e′ ∷ es′)) where

  flatten-direct≃ :
    flatten {d +ₙ e ∷ fs} {d′ +ₙ e′ ∷ gs}
      (direct (zip-++ (leg {d = d} {e = e} zl) (leg {d = d′} {e = e′} zr)) T U)
    ≃ diag (flatten {d ∷ ds} {d′ ∷ es} T) (flatten {e ∷ ds′} {e′ ∷ es′} U)
  flatten-direct≃ = ≃-from-rank _ _
    (trans (rank-flatten-direct zl zr T U) (sym (rank-diag (flatten {d ∷ ds} {d′ ∷ es} T) (flatten {e ∷ ds′} {e′ ∷ es′} U))))

-- Kronecker product.
module _ {ds es ds′ es′ fs gs}
  (zl : Zip _×ₙ_ ds ds′ fs) (zr : Zip _×ₙ_ es es′ gs)
  (T : Tensor (ds ++ es)) (U : Tensor (ds′ ++ es′)) where

  flatten-kronCut≃ :
    flatten {fs} {gs} (kronCut zl zr T U) ≃ (flatten {ds} {es} T KR.⊗ flatten {ds′} {es′} U)
  flatten-kronCut≃ = ≃-from-rank _ _
    (trans (rank-flatten-kronCut-≡ zl zr T U) (sym (kronecker-rank (flatten {ds} {es} T) (flatten {ds′} {es′} U))))
