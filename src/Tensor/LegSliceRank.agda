{-# OPTIONS --safe --without-K #-}
-- Slices and single-vector contractions do not increase the rank of a flattening.
--
-- For a cut N and a set L of legs disjoint from N, every slice P^(L)_ι T has cut rank at most that of T:
--   `rank-slice`      rankCut (keptMask N L) (slice L ι T) ≤ rankCut N T
-- and so has the contraction of a single leg k outside N with any covector u:
--   `rank-contract1`  rankCut (keptMask N (unitMask ds k)) (contract1 ds k u T) ≤ rankCut N T.
-- Both are `Tensor.LegContractionRank.rank-contract` at particular covectors.  The restriction witnesses are
-- `Tensor.LegSlice.slice-restricts` and `contract1-restricts`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.LegSliceRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_≤_)
open import Data.Bool.Base using (false)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (length; lookup)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open CommutativeRing Fld using (Carrier)
open import Tensor.Finite S using (Tensor; Index)
open import Tensor.LegSlice S using (slice; contract1; unitCov; unitMaskCov)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut; rank-contract)

rank-slice : ∀ {ds} (N L : Mask ds) (δ : Disj N L) (ι : Index (Sel ds L)) (T : Tensor ds) →
  rankCut (keptMask N L) (slice L ι T) ≤ rankCut N T
rank-slice N L δ ι T = rank-contract N L δ (unitCov L ι) T

rank-contract1 : ∀ ds (N : Mask ds) (k : Fin (length ds)) → maskAt ds N k ≡ false →
  (u : Fin (lookup ds k) → Carrier) (T : Tensor ds) →
  rankCut (keptMask N (unitMask ds k)) (contract1 ds k u T) ≤ rankCut N T
rank-contract1 ds N k nk u T =
  rank-contract N (unitMask ds k) (disj-unitMask ds N k nk) (unitMaskCov ds k u) T
