{-# OPTIONS --safe --without-K #-}
-- Construction of `CutData` (Arithmetic.CutData) for the cut of a polygon of Z ∪ C.
--
-- Data. Sites P : Fin N → ℚ², masks Z ≠ ∅ and C, a sign vector ss linked to a
-- direction u and a level c (ClipSideHulls.SignLink).
--
--   Qc, qc    hullModel P (Z ∪ C): polygon with the hull of the sites (HullPolygon.hullPolygon);
--   T         t-ordered-rotation Qc u (ClipRotateSorted), a rotation D ++ U of its edges;
--   X         a cut of the rotated walk from rot-start, by the line ⟨u,·⟩ = c;
--   Q⁺, Q⁻    clipped-polygon-hull, cut-polygon-hull (ClipPolygonClipped, ClipPolygonCut);
--   hulls     ClipSideHulls.Plus/Minus with ClipHull.clipped-hull, ClipCutHull.cut-hull.
--
-- Theorem `cutData-of`. Assume
--   X      a cut of the rotated walk (existence: ClipDecomp.clip-cases, `inside`
--          and `outside` excluded when Z ∪ C has sites on both sides of the line);
--   SL     the sign link of ss;
--   MS     the crossing points x₁ X, x₂ X lie in the hull of the seam sites
--          (Z ∩ line) ∪ C (ClipSideHulls.SeamSites), and C lies on the line;
--   chord  Σ run X ≡ chord.
-- Then CutData holds for Z⁺ = closedSide⁺, Z⁻ = closedSide⁻, Zc = Z ∪ C.
-- It is the construction inlined in ClipWidthWitnessNE.planar-witness-cut-seam-NE.
open import Data.Nat.Base using (ℕ)
module Arithmetic.CutDataOf {N : ℕ} where

open import Arithmetic.ClipCutHull using (GenCut; cut-hull)
open import Arithmetic.ClipDecomp using (Cut; ClipCases; clip-cases; inside; outside; cut)
open import Arithmetic.ClipConvGen using (conv-ge₁)
open import Arithmetic.ClipRotationWalk using (rotated-walk)
open import Arithmetic.Zonogon using (conv-bound)
import Data.Rational.Properties as Q
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; _<_)
open import Arithmetic.ProjectionChain using (dot)
open import Relation.Binary.PropositionalEquality using (refl)
open import Arithmetic.ClipHull using (Gen; clipped-hull; x₁; x₂)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ClipPolygonClipped using (clipped-polygon-hull)
open import Arithmetic.ClipPolygonCut using (cut-polygon-hull)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation; t-ordered-rotation)
import Arithmetic.ClipSideHulls as SH
open import Arithmetic.ClipWholeHull using (rot-start; rot-in; rot-out)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ClipZeroOrder using (ZeroOrder)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.CutData {N} using (CutData)
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet)
open import Arithmetic.PlanarModelNE using (PlanarModelNE; hullModel)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Polygon; edges; Vec; vertices; neg)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; Nonempty; _∪_; _∈_)
open import Data.List.Base using (List; _++_; _∷_; [])
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺)
open import Data.Sum.Base using (inj₁)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_)

open Calc QPlane using (Conv; gen; conv-mono)

module _ (P : Fin N → Point) where

  -- The polygon of Z ∪ C, its sorted rotation in direction u.
  polyOf : Subset N → Polygon
  polyOf Y = PlanarModelNE.poly (hullModel P) Y

  rotOf : ∀ Y u → TOrderedRotation (polyOf Y) u
  rotOf Y u = t-ordered-rotation (polyOf Y) u

  -- The rotated walk starts at rot-start; its edges are those of the polygon.
  startOf : ∀ Y u → Vec
  startOf Y u = rot-start (SortedRotation.base (TOrderedRotation.sorted (rotOf Y u))) (PlanarModelNE.base (hullModel P) Y)

  module _ (u : Vec) (c : ℚ) (ss : V.Vec Sign N) (SL : SH.SignLink P u c ss) (Z C : Subset N) (ne : Nonempty Z)
    where
    private
      Zc = Z ∪ C
      M = hullModel P
      T = rotOf Zc u
      R = SortedRotation.base (TOrderedRotation.sorted T)
      p₀ = startOf Zc u

      neZc : Nonempty Zc
      neZc = proj₁ ne , x∈p∪q⁺ (inj₁ (proj₂ ne))

      -- Vertices of the rotated walk and the sites of Z ∪ C span the same hull.
      whole⁺ : ∀ {p} → sites P Zc p → Conv (∈L (vertices p₀ (Rotation.D R ++ Rotation.U R))) p
      whole⁺ m = conv-mono (rot-in R (PlanarModelNE.base M Zc)) (PlanarModelNE.to M neZc (gen m))
      whole⁻ : ∀ {p} → p ∈ₗ vertices p₀ (Rotation.D R ++ Rotation.U R) → Conv (sites P Zc) p
      whole⁻ m = PlanarModelNE.from M neZc (gen (rot-out R (PlanarModelNE.base M Zc) m))

    -- The walk is cut by the line when Z ∪ C has sites strictly on both sides.
    cut-exists : ∀ {a b} → a ∈ Zc → b ∈ Zc → dot u (P a) < c → c < dot u (P b) →
      Cut u c p₀ (Rotation.D R) (Rotation.U R)
    cut-exists {a} {b} ma mb a<c c<b = pick (clip-cases u c p₀ (Rotation.D R) (Rotation.U R)
      (rotated-walk R (PlanarModelNE.base M Zc)) (Rotation.falling R) (Rotation.rising R))
      where
      pick : ClipCases u c p₀ (Rotation.D R) (Rotation.U R) → Cut u c p₀ (Rotation.D R) (Rotation.U R)
      pick (inside _ all) = ⊥-elim (Q.≤⇒≯ (conv-ge₁ u c (whole⁺ (a , ma , refl)) (λ m → all m)) a<c)
      pick (outside _ all) = ⊥-elim (Q.≤⇒≯ (conv-bound u (λ m → Q.<⇒≤ (all m)) (whole⁺ (b , mb , refl))) c<b)
      pick (cut _ X) = X

    -- Typed helper: from the cut-off and clipped polygons to CutData.
    cutData-of : (X : Cut u c p₀ (Rotation.D R) (Rotation.U R)) →
      (MS : SH.SeamSites P u c ss SL Z C (x₁ X) (x₂ X)) →
      ∀ {chord} → sumV (run X) ≡ chord →
      CutData P (closedSide⁺ ss Z C) (closedSide⁻ ss Z C) Zc (meet ss Z C) chord
    cutData-of X MS ch = record
      { X = X ; Q⁺ = proj₁ CP ; Q⁻ = proj₁ CC ; Qc = polyOf Zc
      ; q⁺ = proj₁ (proj₂ CP) ; q⁻ = proj₁ (proj₂ CC) ; qc = PlanarModelNE.base M Zc
      ; pc = pP ; p⁺ = proj₁ (proj₂ (proj₂ CP)) ; p⁻ = proj₁ (proj₂ (proj₂ CC))
      ; f⁺ = λ m → hf⁺ (proj₂ (clipped-hull X) (Pl.plus-⊆ m))
      ; g⁺ = λ m → Pl.plus-⊇ (proj₁ (clipped-hull X) (hg⁺ m))
      ; f⁻ = λ m → hf⁻ (proj₂ (cut-hull X) (Mi.minus-⊆ m))
      ; g⁻ = λ m → Mi.minus-⊇ (proj₁ (cut-hull X) (hg⁻ m))
      ; fc = PlanarModelNE.to M neZc ; gc = PlanarModelNE.from M neZc
      ; chord-eq = ch }
      where
      st = add (Cut.q X) (scale (Cut.t X) (Cut.ed X))
      CP = clipped-polygon-hull T X
      CC = cut-polygon-hull T X st
      hf⁺ = proj₁ (proj₂ (proj₂ (proj₂ CP)))
      hg⁺ = proj₂ (proj₂ (proj₂ (proj₂ CP)))
      hf⁻ = proj₁ (proj₂ (proj₂ (proj₂ CC)))
      hg⁻ = proj₂ (proj₂ (proj₂ (proj₂ CC)))
      pP : edges (polyOf Zc) ↭ Rotation.D R ++ Rotation.U R
      pP = Perm.trans (↭-reflexive (Rotation.split R)) (Perm.trans (++-comm (Rotation.c R) (Rotation.d R)) (↭-reflexive (Rotation.rot R)))

      module Pl = SH.Plus P u c ss SL Z C X
        (Rotation.falling R) (Rotation.rising R)
        (SortedRotation.D-sorted (TOrderedRotation.sorted T)) (SortedRotation.U-sorted (TOrderedRotation.sorted T))
        (ZeroOrder.U-zero (TOrderedRotation.zeros T)) (ZeroOrder.D-zero (TOrderedRotation.zeros T)) MS whole⁺ whole⁻
      module Mi = SH.Minus P u c ss SL Z C X
        (Rotation.falling R) (Rotation.rising R)
        (SortedRotation.D-sorted (TOrderedRotation.sorted T)) (SortedRotation.U-sorted (TOrderedRotation.sorted T))
        (ZeroOrder.U-zero (TOrderedRotation.zeros T)) (ZeroOrder.D-zero (TOrderedRotation.zeros T)) MS whole⁺ whole⁻
