{-# OPTIONS --safe --without-K #-}
-- Contracting legs with covectors does not increase the rank of a flattening.
--
-- For a set N of legs (a `Mask`), `rankCut N T` is the rank of the matrix of T whose rows are indexed by the
-- legs of N and whose columns are indexed by the other legs: the cut rank R_N(T).  The contraction
-- `contract L φs T` (`Tensor.LegContraction`) deletes the legs of L; if L and N are disjoint, its cut is
-- `keptMask N L` and
--
--   `rank-contract` : Disj N L → rankCut (keptMask N L) (contract L φs T) ≤ rankCut N T      (any covectors)
--
-- Proof: a rank-r factorization T = Σ_k L_k ⊗ R_k across the cut (`factor-flatten`) contracts to
-- Σ_k (L_k ∘ rowsUp) ⊗ cOut R_k, because the contraction only acts on the unselected side (`contract-merge`)
-- and is linear (`cOut-sum-scale`).  `Tensor.CutFlattenMono` gives this bound for a restriction; a contraction
-- is a restriction only after dimension-1 legs are inserted and removed again, which a factorization avoids.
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
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.LegContraction S
open CommutativeRing Fld using (_*_; _≈_; setoid)
open import Relation.Binary.Reasoning.Setoid setoid

uncat-cat : ∀ {ds es} (i : Index ds) (j : Index es) → uncat {ds} {es} (cat i j) ≡ (i , j)
uncat-cat {[]}     tt       j = refl
uncat-cat {d ∷ ds} (i , is) j = cong (λ p → (i , proj₁ p) , proj₂ p) (uncat-cat {ds} is j)

-- The tensor T cut into the legs of N and the others, as a tensor on `Sel ++ Unsel`.
view : ∀ {ds} (N : Mask ds) → Tensor ds → Tensor (Sel ds N ++ Unsel ds N)
view N T y = T (mergeT N (proj₁ (uncat y)) (proj₂ (uncat y)))

-- The cut rank R_N(T): rows the legs of N, columns the other legs.
rankCut : ∀ {ds} (N : Mask ds) → Tensor ds → ℕ
rankCut {ds} N T = Solve.rank (flatten {Sel ds N} {Unsel ds N} (view N T))

view-cat : ∀ {ds} (N : Mask ds) (T : Tensor ds) (a : Index (Sel ds N)) (b : Index (Unsel ds N)) →
  view N T (cat a b) ≡ T (mergeT N a b)
view-cat N T a b = cong (λ p → T (mergeT N (proj₁ p) (proj₂ p))) (uncat-cat a b)

-- A cut factorization of T gives one of its contraction.
factor-contract : ∀ {ds r} (N L : Mask ds) (δ : Disj N L) (φs : Cov L) (T : Tensor ds) →
  Factor {Sel ds N} {Unsel ds N} r (view N T) →
  Factor {Sel (Unsel ds L) (keptMask N L)} {Unsel (Unsel ds L) (keptMask N L)} r
    (view (keptMask N L) (contract L φs T))
factor-contract {ds} {r} N L δ φs T F =
  factor (λ k a → left F k (rowsUp N L δ a)) (λ k → cOut N L δ φs (right F k)) eq
  where
  entry : ∀ a b → T (mergeT N a b) ≈ sum {r} (λ k → left F k a * right F k b)
  entry a b = begin
    T (mergeT N a b)           ≡⟨ sym (view-cat N T a b) ⟩
    view N T (cat a b)         ≈⟨ equal F (cat a b) ⟩
    sum {r} (λ k → ⊗ {Sel ds N} {Unsel ds N} (left F k) (right F k) (cat a b))
                               ≈⟨ sum-cong-≋ {r} (λ k → ⊗-cat {Sel ds N} {Unsel ds N} (left F k) (right F k) a b) ⟩
    sum {r} (λ k → left F k a * right F k b) ∎

  eq : ∀ y → view (keptMask N L) (contract L φs T) y
    ≈ sum {r} (λ k → ⊗ (λ a → left F k (rowsUp N L δ a)) (cOut N L δ φs (right F k)) y)
  eq y = begin
    contract L φs T (mergeT (keptMask N L) a e)
      ≈⟨ contract-merge N L δ φs T a e ⟩
    cOut N L δ φs (λ b → T (mergeT N A b)) e
      ≈⟨ cOut-cong N L δ φs (entry A) e ⟩
    cOut N L δ φs (λ b → sum {r} (λ k → left F k A * right F k b)) e
      ≈⟨ cOut-sum-scale N L δ φs (λ k → left F k A) (right F) e ⟩
    sum {r} (λ k → left F k A * cOut N L δ φs (right F k) e)
      ≈⟨ sum-cong-≋ {r} (λ k → sym (⊗-uncat (λ a′ → left F k (rowsUp N L δ a′)) (cOut N L δ φs (right F k)) y)) ⟩
    sum {r} (λ k → ⊗ (λ a′ → left F k (rowsUp N L δ a′)) (cOut N L δ φs (right F k)) y) ∎
    where
    a = proj₁ (uncat y)
    e = proj₂ (uncat y)
    A = rowsUp N L δ a

-- Contracting legs disjoint from the cut with covectors does not increase the cut rank.
rank-contract : ∀ {ds} (N L : Mask ds) (δ : Disj N L) (φs : Cov L) (T : Tensor ds) →
  rankCut (keptMask N L) (contract L φs T) ≤ rankCut N T
rank-contract {ds} N L δ φs T =
  rank-flatten-≤ {Sel (Unsel ds L) (keptMask N L)} {Unsel (Unsel ds L) (keptMask N L)}
    (factor-contract N L δ φs T (factor-flatten {Sel ds N} {Unsel ds N} (view N T)))
