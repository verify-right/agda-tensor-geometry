{-# OPTIONS --safe --without-K #-}
-- CutData of the polygon of Z ∪ C, where C holds the two crossings of the cut line with the
-- polygon of Z.
--
-- Data. Sites pts : Vec Point n, a mask Z, a direction u and a level c, with sites a, b of Z
-- strictly below and above the line ⟨u,·⟩ = c. Let X₀ be the cut of the polygon of Z
-- (Arithmetic.CutDataOf.cut-exists) with crossing points x₁ X₀, x₂ X₀. Extend the sites by
-- these two points (SignLinkCut.addCrossings); C is the mask of the new sites.
--
-- Theorem `cutData-of-crossings`. For the cut X of the polygon of Z ∪ C,
-- CutData holds for the closed sides, Z ∪ C and the chord Σ run X.
--
-- Proof. The line meets the hull of Z only in [x₁ X₀, x₂ X₀] (ClipSegmentIn.chord-seg
-- for X₀). By Arithmetic.CutSeam.seam-of-line-hull, the crossings of X lie in the hull of the
-- seam sites; Arithmetic.CutDataOf.cutData-of concludes. The strictness of Z is the only
-- hypothesis. `chord-eq` holds by reflexivity and `chord-diff` identifies the chord with
-- x₂ X − x₁ X.
module Arithmetic.CutDataCrossings where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipHull using (x₁; x₂; chord)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation)
import Arithmetic.ClipSideHulls as SH
open import Arithmetic.ClipSegmentIn using (chord-seg)
open import Arithmetic.ClipWholeHull using (rot-in; rot-out)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ClipZeroOrder using (ZeroOrder)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.CutCrossHull using (cross₁-hull; cross₂-hull)
open import Arithmetic.CutData using (CutData)
import Arithmetic.CutDataOf as CD
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet)
open import Arithmetic.CutSeam using (seam-of-line-hull)
open import Arithmetic.CutSeamSites using (signOf; Located; located-keep; located-keep⁻¹; located-seam⁻¹)
open import Arithmetic.PlanarModelNE using (PlanarModelNE; hullModel)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Arithmetic.SeamCrossings using (form)
open import Arithmetic.SignLinkCut using (signLink; addCrossings; crossingMask; crossing-maskSites)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; _↑ˡ_)
import Data.Fin.Base as Fin
open import Data.Fin.Subset using (Subset; Nonempty; inside; outside; _∈_; _∪_; ⊥)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻; ∉⊥)
open import Data.List.Base using (_++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
import Data.Vec.Base as V
import Data.Vec.Properties as VP
import Data.Rational.Properties as Q
open import Data.Rational.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem)

private
  unit-pt : ∀ p → add (scale 1ℚ p) (scale 0ℚ p) ≡ p
  unit-pt (a , b) = cong₂ _,_ (l a) (l b)
    where
    l : ∀ a → 1ℚ *ℚ a +ℚ 0ℚ *ℚ a ≡ a
    l = solve-∀

-- The vertices of the sorted rotation of the polygon of Y span the hull of the sites Y.
module Whole {N : ℕ} (P : Fin N → Point) (Y : Subset N) (neY : Nonempty Y) (u : Vec) where
  private
    M = hullModel P
    R = SortedRotation.base (TOrderedRotation.sorted (CD.rotOf {N} P Y u))
    p₀ = CD.startOf {N} P Y u

  whole⁺ : ∀ {p} → sites P Y p → Conv (∈L (vertices p₀ (Rotation.D R ++ Rotation.U R))) p
  whole⁺ m = conv-mono (rot-in R (PlanarModelNE.base M Y)) (PlanarModelNE.to M neY (gen m))

  whole⁻ : ∀ {p} → p ∈ₗ vertices p₀ (Rotation.D R ++ Rotation.U R) → Conv (sites P Y) p
  whole⁻ m = PlanarModelNE.from M neY (gen (rot-out R (PlanarModelNE.base M Y) m))

module _ {n : ℕ} (pts : V.Vec Point n) (u : Vec) (c : ℚ) (Z : Subset n) (ne : Nonempty Z)
  {a b : Fin n} (ma : a ∈ Z) (mb : b ∈ Z)
  (a<c : dot u (V.lookup pts a) < c) (c<b : c < dot u (V.lookup pts b)) where

  private
    P₀ = V.lookup pts
    ss₀ = V.map (signOf (form u c)) pts
    SL₀ = signLink pts u c
    Zc₀ = Z ∪ ⊥
    neZc₀ : Nonempty Zc₀
    neZc₀ = proj₁ ne , x∈p∪q⁺ (inj₁ (proj₂ ne))

  -- The cut of the polygon of Z and its crossings.
  X₀ : Cut u c (CD.startOf {n} P₀ Zc₀ u) _ _
  X₀ = CD.cut-exists {n} P₀ u c ss₀ SL₀ Z ⊥ ne (x∈p∪q⁺ (inj₁ ma)) (x∈p∪q⁺ (inj₁ mb)) a<c c<b

  crossing₁ crossing₂ : Point
  crossing₁ = x₁ X₀
  crossing₂ = x₂ X₀

  pts′ : V.Vec Point (n + 2)
  pts′ = addCrossings pts u c crossing₁ crossing₂ (Cut.exit-line X₀) (Cut.entry-line X₀)

  private
    P′ = V.lookup pts′
    Z′ : Subset (n + 2)
    Z′ = Z V.++ V.replicate 2 outside
    C′ = crossingMask pts u c crossing₁ crossing₂ (Cut.exit-line X₀) (Cut.entry-line X₀)
    Zc′ = Z′ ∪ C′
    ss′ = V.map (signOf (form u c)) pts′
    SL′ = signLink pts′ u c
    qs = crossing₁ V.∷ crossing₂ V.∷ V.[]

    toL : ∀ {m} (Q : V.Vec Point m) (S : Subset m) {p} → sites (V.lookup Q) S p → Located Q S p
    toL Q S (i , mem , e) = i , VP.[]=⇒lookup mem , e

    fromL : ∀ {m} (Q : V.Vec Point m) (S : Subset m) {p} → Located Q S p → sites (V.lookup Q) S p
    fromL Q S (i , mem , e) = i , VP.lookup⇒[]= i S mem , e

    keep : ∀ {p} → sites P₀ Z p → sites P′ Z′ p
    keep s = fromL pts′ Z′ (located-keep pts qs {S = Z} (toL pts Z s))

    unkeep : ∀ {p} → sites P′ Z′ p → sites P₀ Z p
    unkeep s = fromL pts Z (located-keep⁻¹ pts qs {S = Z} (toL pts′ Z′ s))

    ∪⊥⁻ : ∀ {i} → i ∈ Zc₀ → i ∈ Z
    ∪⊥⁻ {i} m = [ (λ mz → mz) , (λ m⊥ → ⊥-elim (∉⊥ m⊥)) ]′ (x∈p∪q⁻ Z ⊥ m)

    keepZc₀ : ∀ {p} → sites P₀ Zc₀ p → sites P′ Z′ p
    keepZc₀ (i , m , e) = keep (i , ∪⊥⁻ m , e)

    unkeepZc₀ : ∀ {p} → sites P′ Z′ p → sites P₀ Zc₀ p
    unkeepZc₀ s = unkeep′ (unkeep s)
      where
      unkeep′ : ∀ {p} → sites P₀ Z p → sites P₀ Zc₀ p
      unkeep′ (i , mz , e) = i , x∈p∪q⁺ (inj₁ mz) , e

    module W₀ = Whole P₀ Zc₀ neZc₀ u

    -- The line meets the hull of the sites Z only in [x₁ X₀, x₂ X₀].
    LH : ∀ {x} → Conv (sites P′ Z′) x → dot u x ≡ c →
      ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α +ℚ β ≡ 1ℚ × x ≡ add (scale α crossing₁) (scale β crossing₂)
    LH {x} cx l = fin (chord-seg (Rotation.falling R₀) (Rotation.rising R₀)
      (SortedRotation.D-sorted (TOrderedRotation.sorted T₀)) (SortedRotation.U-sorted (TOrderedRotation.sorted T₀))
      (ZeroOrder.U-zero (TOrderedRotation.zeros T₀)) (ZeroOrder.D-zero (TOrderedRotation.zeros T₀)) X₀
      hx hx (Q.nonNegative⁻¹ 1ℚ) Q.≤-refl (Q.+-identityʳ 1ℚ) (trans (cong (dot u) (unit-pt x)) l))
      where
      T₀ = CD.rotOf {n} P₀ Zc₀ u
      R₀ = SortedRotation.base (TOrderedRotation.sorted T₀)
      hx = conv-idem (conv-mono W₀.whole⁺ (conv-mono unkeepZc₀ cx))
      fin : (∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α +ℚ β ≡ 1ℚ ×
              add (scale 1ℚ x) (scale 0ℚ x) ≡ add (scale α crossing₁) (scale β crossing₂)) →
        ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α +ℚ β ≡ 1ℚ × x ≡ add (scale α crossing₁) (scale β crossing₂)
      fin (α , β , nα , nβ , s , e) = α , β , nα , nβ , s , trans (sym (unit-pt x)) e

    -- The crossings lie in the hull of the sites Z.
    hull₁ : Conv (sites P′ Z′) crossing₁
    hull₁ = conv-mono keepZc₀ (conv-idem (conv-mono W₀.whole⁻ (cross₁-hull X₀)))

    hull₂ : Conv (sites P′ Z′) crossing₂
    hull₂ = conv-mono keepZc₀ (conv-idem (conv-mono W₀.whole⁻ (cross₂-hull X₀)))

    -- CH: the sites of C lie in the hull of the sites Z.
    CH : ∀ {z} → z ∈ C′ → Conv (sites P′ Z′) (P′ z)
    CH {z} m = at (located-seam⁻¹ pts qs (z , VP.[]=⇒lookup m , refl))
      where
      at : (∃ λ j → V.lookup qs j ≡ P′ z) → Conv (sites P′ Z′) (P′ z)
      at (Fin.zero , e) = subst (Conv (sites P′ Z′)) e hull₁
      at (Fin.suc Fin.zero , e) = subst (Conv (sites P′ Z′)) e hull₂

    MC = crossing-maskSites pts u c crossing₁ crossing₂ (Cut.exit-line X₀) (Cut.entry-line X₀) ss′

    keepIx : ∀ {i} → i ∈ Z → (i ↑ˡ 2) ∈ Z′
    keepIx {i} m = VP.lookup⇒[]= (i ↑ˡ 2) Z′ (proj₁ (proj₂ (located-keep pts qs {S = Z} (i , VP.[]=⇒lookup m , refl))))

    ne′ : Nonempty Z′
    ne′ = (proj₁ ne ↑ˡ 2) , keepIx (proj₂ ne)

    neZc′ : Nonempty Zc′
    neZc′ = proj₁ ne′ , x∈p∪q⁺ (inj₁ (proj₂ ne′))

    pos : ∀ i → P′ (i ↑ˡ 2) ≡ P₀ i
    pos i = VP.lookup-++ˡ pts qs i

  -- The crossings lie on the line and the line meets the hull of the sites Z only between them.
  crossing₁-line : dot u crossing₁ ≡ c
  crossing₁-line = Cut.exit-line X₀

  crossing₂-line : dot u crossing₂ ≡ c
  crossing₂-line = Cut.entry-line X₀

  crossing₁-conv : Conv (sites P₀ Z) crossing₁
  crossing₁-conv = conv-mono unkeep hull₁

  crossing₂-conv : Conv (sites P₀ Z) crossing₂
  crossing₂-conv = conv-mono unkeep hull₂

  line-chord : ∀ {x} → Conv (sites P₀ Z) x → dot u x ≡ c →
    ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α +ℚ β ≡ 1ℚ × x ≡ add (scale α crossing₁) (scale β crossing₂)
  line-chord cx l = LH (conv-mono keep cx) l

  -- The cut of the polygon of Z ∪ C.
  X : Cut u c (CD.startOf {n + 2} P′ Zc′ u) _ _
  X = CD.cut-exists {n + 2} P′ u c ss′ SL′ Z′ C′ ne′
    (x∈p∪q⁺ (inj₁ (keepIx ma))) (x∈p∪q⁺ (inj₁ (keepIx mb)))
    (subst (_< c) (cong (dot u) (sym (pos a))) a<c) (subst (c <_) (cong (dot u) (sym (pos b))) c<b)

  -- Theorem. CutData of the closed sides, with chord Σ run X.
  cutData-of-crossings : CutData P′ (closedSide⁺ ss′ Z′ C′) (closedSide⁻ ss′ Z′ C′) Zc′ (meet ss′ Z′ C′) (sumV (run X))
  cutData-of-crossings = CD.cutData-of {n + 2} P′ u c ss′ SL′ Z′ C′ ne′ X
    (seam-of-line-hull P′ u c ss′ SL′ Z′ C′ crossing₁ crossing₂ LH MC (λ {z} → CH {z}) X (Whole.whole⁻ P′ Zc′ neZc′ u)) refl

  -- The chord runs from the first to the second crossing.
  chord-diff : add (x₁ X) (sumV (run X)) ≡ x₂ X
  chord-diff = chord X
