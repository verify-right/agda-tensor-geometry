{-# OPTIONS --safe --without-K #-}
-- Contracting legs with covectors does not increase the rank of a flattening.
--
-- For roles `rs` (`Tensor.CutRoles`), `rankCut rs T` is the rank of the matrix of T whose rows are indexed by
-- the `row` legs and whose columns are indexed by all other legs (`col` and `ctr`).  The contraction
-- `contract rs φs T` (`Tensor.LegContraction`) has the `ctr` legs deleted; its flattening has the same rows
-- and the `col` legs as columns, and is `rankCut (keptRoles ds rs)`.
--
--   `rank-contract` : rankCut (keptRoles ds rs) (contract rs φs T) ≤ rankCut rs T      (any covectors)
--
-- Proof: a rank-r factorization T = Σ_k L_k ⊗ R_k across the cut (`factor-flatten`) contracts to
-- Σ_k (L_k ∘ rowsUp) ⊗ cOut R_k, because the contraction only acts on the non-row side (`contract-merge`) and
-- is linear (`cOut-sum-scale`).  This is `Tensor.CutFlattenMono` for a contraction, which is a restriction
-- only after dimension-1 legs are inserted and removed again; a factorization avoids that reindexing.
-- Source: `Restricts.flatRank_le` (asymptotic-tensor-rank-semicontinuity, MaxRankBound.lean) for the
-- restriction half; `Tensor.CutFlattenMono` in this library.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.LegContractionRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor; Index; sum; sum-cong-≋)
open import Tensor.CutRank S using (Factor; factor; left; right; equal)
open import Tensor.CutRankProduct S using (cat; uncat; ⊗-cat; ⊗-uncat)
open import Tensor.Product S using (⊗)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; rank-flatten-≤; factor-flatten)
open import Tensor.CutRoles
open import Tensor.LegContraction S
open CommutativeRing Fld using (_*_; _≈_; setoid)
open import Relation.Binary.Reasoning.Setoid setoid

uncat-cat : ∀ {ds es} (i : Index ds) (j : Index es) → uncat {ds} {es} (cat i j) ≡ (i , j)
uncat-cat {[]}     tt       j = refl
uncat-cat {d ∷ ds} (i , is) j = cong (λ p → (i , proj₁ p) , proj₂ p) (uncat-cat {ds} is j)

-- The tensor T cut into the `row` legs and the others, as a tensor on `Rows ++ Outs`.
view : ∀ {ds} (rs : Roles ds) → Tensor ds → Tensor (Rows ds rs ++ Outs ds rs)
view rs T y = T (mergeT rs (proj₁ (uncat y)) (proj₂ (uncat y)))

-- The flattening rank of T with rows the `row` legs and columns all other legs.
rankCut : ∀ {ds} (rs : Roles ds) → Tensor ds → ℕ
rankCut {ds} rs T = Solve.rank (flatten {Rows ds rs} {Outs ds rs} (view rs T))

view-cat : ∀ {ds} (rs : Roles ds) (T : Tensor ds) (a : Index (Rows ds rs)) (b : Index (Outs ds rs)) →
  view rs T (cat a b) ≡ T (mergeT rs a b)
view-cat rs T a b = cong (λ p → T (mergeT rs (proj₁ p) (proj₂ p))) (uncat-cat a b)

-- A cut factorization of T gives one of its contraction.
factor-contract : ∀ {ds r} (rs : Roles ds) (φs : Cov rs) (T : Tensor ds) →
  Factor {Rows ds rs} {Outs ds rs} r (view rs T) →
  Factor {Rows (Kept ds rs) (keptRoles ds rs)} {Outs (Kept ds rs) (keptRoles ds rs)} r
    (view (keptRoles ds rs) (contract rs φs T))
factor-contract {ds} {r} rs φs T F =
  factor (λ k a → left F k (rowsUp rs a)) (λ k → cOut rs φs (right F k)) eq
  where
  entry : ∀ a b → T (mergeT rs a b) ≈ sum {r} (λ k → left F k a * right F k b)
  entry a b = begin
    T (mergeT rs a b)           ≡⟨ sym (view-cat rs T a b) ⟩
    view rs T (cat a b)         ≈⟨ equal F (cat a b) ⟩
    sum {r} (λ k → ⊗ {Rows ds rs} {Outs ds rs} (left F k) (right F k) (cat a b))
                                ≈⟨ sum-cong-≋ {r} (λ k → ⊗-cat {Rows ds rs} {Outs ds rs} (left F k) (right F k) a b) ⟩
    sum {r} (λ k → left F k a * right F k b) ∎

  eq : ∀ y → view (keptRoles ds rs) (contract rs φs T) y
    ≈ sum {r} (λ k → ⊗ (λ a → left F k (rowsUp rs a)) (cOut rs φs (right F k)) y)
  eq y = begin
    contract rs φs T (mergeT (keptRoles ds rs) a e)
      ≈⟨ contract-merge rs φs T a e ⟩
    cOut rs φs (λ b → T (mergeT rs A b)) e
      ≈⟨ cOut-cong rs φs (entry A) e ⟩
    cOut rs φs (λ b → sum {r} (λ k → left F k A * right F k b)) e
      ≈⟨ cOut-sum-scale rs φs (λ k → left F k A) (right F) e ⟩
    sum {r} (λ k → left F k A * cOut rs φs (right F k) e)
      ≈⟨ sum-cong-≋ {r} (λ k → sym (⊗-uncat (λ a′ → left F k (rowsUp rs a′)) (cOut rs φs (right F k)) y)) ⟩
    sum {r} (λ k → ⊗ (λ a′ → left F k (rowsUp rs a′)) (cOut rs φs (right F k)) y) ∎
    where
    a = proj₁ (uncat y)
    e = proj₂ (uncat y)
    A = rowsUp rs a

-- Contracting legs with covectors does not increase the flattening rank.
rank-contract : ∀ {ds} (rs : Roles ds) (φs : Cov rs) (T : Tensor ds) →
  rankCut (keptRoles ds rs) (contract rs φs T) ≤ rankCut rs T
rank-contract {ds} rs φs T =
  rank-flatten-≤ {Rows (Kept ds rs) (keptRoles ds rs)} {Outs (Kept ds rs) (keptRoles ds rs)}
    (factor-contract rs φs T (factor-flatten {Rows ds rs} {Outs ds rs} (view rs T)))
