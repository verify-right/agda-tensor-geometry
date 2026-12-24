{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 over lists from the price laws alone.
--
-- Arithmetic.A9Induction.a10-edge‴ takes the hypotheses `leaf`, `prices`, `converse` and `edges`. Two are now theorems:
--   edges   Arithmetic.EdgeCutCrossingEdge.crossing-edge   (the crossings lie on edges of the hull polygon),
--   leaf    Arithmetic.TriplePriceLeaf.triple              (from `TriplePriceLaw`, the triangle bound).
-- What remains is a price: `TriplePriceLaw`, the Euclidean price laws `prices` and the converse laws `converse`.
module Arithmetic.A9Final where

open import Arithmetic.A9Induction using (module Over‴)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EdgeCutCrossingEdge using (crossing-edge)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.EdgeCutNodeHyp using (module Node)
open import Arithmetic.EdgeCutGeometry using (Crossings)
open import Arithmetic.EdgeCutCrossingsOrdered using (crossings-ordered)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
import Arithmetic.ListPrice
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.TriplePriceLeaf using (TriplePriceLaw; triple)
open import Data.List.Base using (List)
open import Data.Product.Base using (∃)
open import Level using () renaming (zero to lzero)

module Final (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δL : List Point → V) (P : Arithmetic.ListPrice.ListPrice G δL) where

  module O‴ = Over‴ G L S D H ℓ isℓ total δL P
  open Node G L S D H ℓ isℓ total δL P using (PriceConverseLaws; module PL)

  -- The remaining hypotheses of Lemma A.10 (non-collinear S ⊑ S′ ⇒ e S ≤ e S′).
  record Hyp⁗ : Set where
    field
      law : TriplePriceLaw G L S D H ℓ isℓ total δL P
      prices : ∀ W → PL.EuclideanPriceLaws W
      converse : ∀ W → PriceConverseLaws W

  hyp‴ : Hyp⁗ → O‴.Hyp‴
  hyp‴ h = record
    { leaf = record { triple = triple G L S D H ℓ isℓ total δL P law }
    ; prices = prices
    ; converse = converse
    ; edges = λ p q {Z} a∈ a⁺ b∈ b⁻ ip iq p≢q → crossing-edge p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
    }
    where open Hyp⁗ h

  a10-final : (h : Hyp⁗) → ∀ {S₀ S′} → NonCollinear S₀ → Over._⊑_ G L S D H ℓ isℓ total δL P S₀ S′ →
    Over.eL G L S D H ℓ isℓ total δL P S₀ ≤ Over.eL G L S D H ℓ isℓ total δL P S′
  a10-final h = O‴.a10-edge‴ (hyp‴ h)
