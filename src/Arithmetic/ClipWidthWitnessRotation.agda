{-# OPTIONS --safe --without-K #-}
-- The planar cut witness with the rotation hypothesis discharged.
--
-- `ClipWidthWitnessNE.planar-witness-cut-seam-NE` takes `T : TOrderedRotation (poly (Z ∪ C)) u`,
-- the falling and rising edge blocks of the hull polygon in direction u with the edges
-- parallel to the cut line ordered. `ClipRotateSorted.t-ordered-rotation` constructs it for
-- every polygon, so the hypothesis is removed: `X` is a cut of the blocks of that rotation.
-- `HullPolygonClient.hullClient` supplies the sorted part for the hull polygon of a list;
-- the zero-order part comes from `t-ordered-rotation`, which covers both.
open import Data.Nat.Base using (ℕ)
module Arithmetic.ClipWidthWitnessRotation {n : ℕ} where

open import Arithmetic.ClipDecomp using (Cut)
import Arithmetic.ClipSideHulls as SH
open import Arithmetic.ClipHull using (x₁; x₂)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation; t-ordered-rotation)
open import Arithmetic.ClipWidthCut using (sites)
import Arithmetic.ClipWidthWitnessNE as W
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet)
open import Arithmetic.FiniteHullBound {n} using (module OverG)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.Intersecting {n} using (module Prices)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PlanarModelNE
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _∪_; Nonempty)
open import Data.List.Base using (_++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Data.Product.Base using (∃; proj₁)
import Data.Vec.Base
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_)

open Calc QPlane using (Conv)

module _ {pts : Fin n → Point} (M : PlanarModelNE pts)
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  where
  module _ (δ′ : Subset n → V)
    (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ′)
    (point : ∀ p → δ′ (Data.Fin.Subset.⁅ p ⁆) ≡ 0#)
    (grows : ∀ {A B} → Nonempty A → A Data.Fin.Subset.⊆ B → δ′ A ≤ δ′ B)
    (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ′) where
    private module O = OverG G δ′ sub point grows cancel (w M G L S D H ℓ isℓ total)
    private
      rot : ∀ Z C u → TOrderedRotation (PlanarModelNE.poly M (Z ∪ C)) u
      rot Z C u = t-ordered-rotation (PlanarModelNE.poly M (Z ∪ C)) u

    planar-witness-cut-rot-NE : ∀ {u} (Z : Subset n) (ss : Data.Vec.Base.Vec Sign n) (C : Subset n) (ne : Nonempty Z)
      {c p₀} →
      let T = rot Z C u ; B = SortedRotation.base (TOrderedRotation.sorted T) in
      (X : Cut u c p₀ (Rotation.D B) (Rotation.U B)) →
      (SL : SH.SignLink pts u c ss) (MS : SH.SeamSites pts u c ss SL Z C (x₁ X) (x₂ X)) →
      (whole⁺ : ∀ {p} → sites pts (Z ∪ C) p →
         Conv (∈L (vertices p₀ (Rotation.D B ++ Rotation.U B))) p) →
      (whole⁻ : ∀ {p} → p ∈ₗ vertices p₀ (Rotation.D B ++ Rotation.U B) →
         Conv (sites pts (Z ∪ C)) p) →
      (cert : ∀ {z} → z ∈ C → O.St.Hull Z z) (p q : Fin n)
      (pk : p ∈ meet ss Z C) (qk : q ∈ meet ss Z C)
      (line : ∀ {z} → z ∈ meet ss Z C → O.St.Between p z q) →
      (hull-geom : ∀ {Z′ z} → O.St.Hull Z′ z → Conv (sites pts Z′) (pts z)) →
      (∀ {l} → LengthLaws.IsLen L (sumV (run X)) l → w M G L S D H ℓ isℓ total (meet ss Z C) ≡ l) →
      LengthLaws.IsLen L (sumV (run X)) (O.St.d p q) →
      ∀ {Z⁺ Z⁻} → Z⁺ ≡ closedSide⁺ ss Z C → Z⁻ ≡ closedSide⁻ ss Z C → O.CutWitness Z Z⁺ Z⁻
    planar-witness-cut-rot-NE {u} Z ss C ne X =
      W.planar-witness-cut-seam-NE M G L S D H ℓ isℓ total δ′ sub point grows cancel Z ss C ne (rot Z C u) X
