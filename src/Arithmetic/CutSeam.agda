{-# OPTIONS --safe --without-K #-}
-- The seam hypothesis of Arithmetic.CutDataOf.cutData-of from a line-hull bound.
--
-- Data. As in Arithmetic.ClipSideHulls: sites pts, masks Z, C, a sign link, and a
-- cut X of a walk whose vertices span the hull of the sites Z ∪ C.
-- Let a, b be two points such that
--
--   LH   every point of the hull of the sites Z on the line ⟨u,·⟩ = c lies in
--        the segment [a,b];
--   MC   the sites of C lie on the line and their hull contains a and b;
--   CH   the sites of C lie in the hull of the sites Z.
--
-- Theorem `seam-of-line-hull`. The crossing points x₁ X, x₂ X lie in the hull of
-- the seam sites (ClipSideHulls.SeamSites).
--
-- Proof. x₁ X and x₂ X lie in the hull of the walk (CutCrossHull), which is the hull
-- of the sites Z ∪ C, hence of Z by CH, and on the line. By LH they lie in [a,b],
-- hence in the hull of the sites C by MC; mask→seam concludes.
module Arithmetic.CutSeam where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipHull using (x₁; x₂)
import Arithmetic.ClipSideHulls as SH
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.CutCrossHull using (cross₁-hull; cross₂-hull)
open import Arithmetic.CutMasks using (Sign)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _∪_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁻)
open import Data.List.Base using (List; _++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _≤_)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem; conv-mix)

module _ {n : ℕ} (pts : Fin n → Point) (u : Vec) (c : ℚ) (ss : V.Vec Sign n)
         (SL : SH.SignLink pts u c ss) (Z C : Subset n) (a b : Point)
  -- LH: the line meets the hull of the sites Z only in [a,b]
  (LH : ∀ {x} → Conv (sites pts Z) x → dot u x ≡ c →
    ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × x ≡ add (scale α a) (scale β b))
  -- MC: the sites of C lie on the line and span a and b
  (MC : SH.MaskSites pts u c ss C a b)
  -- CH: the sites of C lie in the hull of the sites Z
  (CH : ∀ {z} → z ∈ C → Conv (sites pts Z) (pts z))
  where

  private
    open SH.MaskSites MC using (on-line) renaming (cross₁ to ca; cross₂ to cb)

    in-seg : ∀ {x} → Conv (sites pts Z) x → dot u x ≡ c → Conv (sites pts C) x
    in-seg cx l with LH cx l
    ... | α , β , nα , nβ , s , refl = conv-mix α β nα nβ s ca cb

    hullZ : ∀ {p} → sites pts (Z ∪ C) p → Conv (sites pts Z) p
    hullZ (i , m , refl) with x∈p∪q⁻ Z C m
    ... | inj₁ mz = gen (i , mz , refl)
    ... | inj₂ mc = CH mc

  module _ {p₀ D′ U′} (X : Cut u c p₀ D′ U′)
    (whole⁻ : ∀ {p} → p ∈ₗ vertices p₀ (D′ ++ U′) → Conv (sites pts (Z ∪ C)) p) where

    private
      hull-of : ∀ {x} → Conv (∈L (vertices p₀ (D′ ++ U′))) x → Conv (sites pts Z) x
      hull-of cx = conv-idem (conv-mono hullZ (conv-idem (conv-mono whole⁻ cx)))

    mask-of-line-hull : SH.MaskSites pts u c ss C (x₁ X) (x₂ X)
    mask-of-line-hull = record
      { on-line = on-line
      ; cross₁ = in-seg (hull-of (cross₁-hull X)) (Cut.exit-line X)
      ; cross₂ = in-seg (hull-of (cross₂-hull X)) (Cut.entry-line X) }

    seam-of-line-hull : SH.SeamSites pts u c ss SL Z C (x₁ X) (x₂ X)
    seam-of-line-hull = SH.mask→seam pts u c ss SL Z C mask-of-line-hull
