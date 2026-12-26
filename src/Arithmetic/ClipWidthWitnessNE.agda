{-# OPTIONS --safe --without-K #-}
-- The planar cutting witness: `CutWitness` (Arithmetic.FiniteHullBound) for the
-- width model w X = width (poly X) of Arithmetic.PlanarModelNE.
--
--   planar-witness-NE           from polygons Q⁺, Q⁻ with the edges of the clipped and
--                               the cut-off walk and the hulls of the two closed sides;
--   planar-witness-cut-gen-NE   Q⁺ and Q⁻ are constructed (`clipped-polygon-hull`,
--                               `cut-polygon-hull`); the hulls of the closed sides are
--                               the hulls of the generators `Gen X`, `GenCut X`;
--   planar-witness-cut-seam-NE  the hull equalities follow from the sign link, the
--                               sites on the seam, and the hull of the walk of Z ∪ C
--                               (Arithmetic.ClipSideHulls).
--
-- `hull-geom` says that an abstract hull certificate Hull Z z gives pts z ∈ conv Z,
-- `chord-d` that the chord has length d p q.
open import Data.Nat.Base using (ℕ)
module Arithmetic.ClipWidthWitnessNE {n : ℕ} where
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipHull using (Gen; clipped-hull; x₁; x₂)
import Arithmetic.ClipSideHulls as SH
open import Arithmetic.ClipZeroOrder using (ZeroOrder)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Arithmetic.ClipCutHull using (GenCut; cut-hull)
open import Arithmetic.ClipPolygonClipped using (clipped-polygon-hull)
open import Arithmetic.ClipPolygonCut using (cut-polygon-hull)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.PlanarModelNE
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet)
open import Arithmetic.FiniteHullBound {n} using (module OverG)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.Intersecting {n} using (module Prices)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.OrderedGroup using (Scaling)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Polygon; edges; Vec; vertices; neg)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; _∪_; Nonempty; _⊆_)
open import Data.List.Base using (List; _++_; _∷_; [])
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
import Data.Vec.Base
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open Calc QPlane using (Conv)

module _ {pts : Fin n → Point} (M : PlanarModelNE pts)
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δ : Subset n → V)
  (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0#)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ) where

  private module O = OverG G δ sub point grows cancel (w M G L S D H ℓ isℓ total)

  planar-witness-NE : ∀ {u c p₀ D′ U′} (X : Cut u c p₀ D′ U′)
    (Z : Subset n) (ss : Data.Vec.Base.Vec Sign n) (C : Subset n) (ne : Nonempty Z)
    (cert : ∀ {z} → z ∈ C → O.St.Hull Z z) (p q : Fin n)
    (pk : p ∈ meet ss Z C) (qk : q ∈ meet ss Z C)
    (line : ∀ {z} → z ∈ meet ss Z C → O.St.Between p z q) →
    (hull-geom : ∀ {Z′ z} → O.St.Hull Z′ z → Conv (sites pts Z′) (pts z)) →
    (Q⁺ Q⁻ : Polygon) (q⁺ q⁻ : Vec) →
    edges (PlanarModelNE.poly M (Z ∪ C)) ↭ D′ ++ U′ → edges Q⁺ ↭ dropZero (clipped X) →
    edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) →
    (∀ {x} → Conv (sites pts (closedSide⁺ ss Z C)) x → Conv (∈L (vertices q⁺ (edges Q⁺))) x) →
    (∀ {x} → Conv (∈L (vertices q⁺ (edges Q⁺))) x → Conv (sites pts (closedSide⁺ ss Z C)) x) →
    (∀ {x} → Conv (sites pts (closedSide⁻ ss Z C)) x → Conv (∈L (vertices q⁻ (edges Q⁻))) x) →
    (∀ {x} → Conv (∈L (vertices q⁻ (edges Q⁻))) x → Conv (sites pts (closedSide⁻ ss Z C)) x) →
    (∀ {l} → LengthLaws.IsLen L (sumV (run X)) l → w M G L S D H ℓ isℓ total (meet ss Z C) ≡ l) →
    LengthLaws.IsLen L (sumV (run X)) (O.St.d p q) →
    ∀ {Z⁺ Z⁻} → Z⁺ ≡ closedSide⁺ ss Z C → Z⁻ ≡ closedSide⁻ ss Z C → O.CutWitness Z Z⁺ Z⁻
  planar-witness-NE X Z ss C ne cert p q pk qk line hull-geom Q⁺ Q⁻ q⁺ q⁻ pP p⁺ p⁻ f⁺ g⁺ f⁻ g⁻ flat chord-d plus minus = record
    { ss = ss ; C = C ; ne = ne ; cert = cert ; p = p ; q = q ; pk = pk ; qk = qk ; line = line
    ; plus = plus ; minus = minus
    ; widths = widths-clip-NE M G L S D H ℓ isℓ total X (closedSide⁺ ss Z C) (closedSide⁻ ss Z C) (Z ∪ C) (meet ss Z C)
        Q⁺ Q⁻ q⁺ q⁻ pP p⁺ p⁻ f⁺ g⁺ f⁻ g⁻ flat
    ; hull-w = hull-w-planar-NE M G L S D H ℓ isℓ total Z C ne (λ m → hull-geom (cert m))
    ; flat-w = flat chord-d
    }


  -- The clipped side and the cut-off side stated on the generators `Gen X`, `GenCut X`.
  planar-witness-cut-gen-NE : ∀ {u} (Z : Subset n) (ss : Data.Vec.Base.Vec Sign n) (C : Subset n) (ne : Nonempty Z)
    (T : TOrderedRotation (PlanarModelNE.poly M (Z ∪ C)) u) {c p₀}
    (X : Cut u c p₀ (Rotation.D (SortedRotation.base (TOrderedRotation.sorted T)))
                    (Rotation.U (SortedRotation.base (TOrderedRotation.sorted T)))) →
    (cert : ∀ {z} → z ∈ C → O.St.Hull Z z) (p q : Fin n)
    (pk : p ∈ meet ss Z C) (qk : q ∈ meet ss Z C)
    (line : ∀ {z} → z ∈ meet ss Z C → O.St.Between p z q) →
    (hull-geom : ∀ {Z′ z} → O.St.Hull Z′ z → Conv (sites pts Z′) (pts z)) →
    (∀ {x} → Conv (sites pts (closedSide⁺ ss Z C)) x → Conv (Gen X) x) →
    (∀ {x} → Conv (Gen X) x → Conv (sites pts (closedSide⁺ ss Z C)) x) →
    (∀ {x} → Conv (sites pts (closedSide⁻ ss Z C)) x → Conv (GenCut X) x) →
    (∀ {x} → Conv (GenCut X) x → Conv (sites pts (closedSide⁻ ss Z C)) x) →
    (∀ {l} → LengthLaws.IsLen L (sumV (run X)) l → w M G L S D H ℓ isℓ total (meet ss Z C) ≡ l) →
    LengthLaws.IsLen L (sumV (run X)) (O.St.d p q) →
    ∀ {Z⁺ Z⁻} → Z⁺ ≡ closedSide⁺ ss Z C → Z⁻ ≡ closedSide⁻ ss Z C → O.CutWitness Z Z⁺ Z⁻
  planar-witness-cut-gen-NE {u} Z ss C ne T X cert p q pk qk line hull-geom gen⁺ gen⁺⁻ gen⁻ gen⁻⁻ flat chord-d plus minus =
    go⁺ (clipped-polygon-hull T X) (cut-polygon-hull T X (add (Cut.q X) (scale (Cut.t X) (Cut.ed X))))
    where
    R = SortedRotation.base (TOrderedRotation.sorted T)
    pP : edges (PlanarModelNE.poly M (Z ∪ C)) ↭ Rotation.D R ++ Rotation.U R
    pP = Perm.trans (↭-reflexive (Rotation.split R)) (Perm.trans (++-comm (Rotation.c R) (Rotation.d R)) (↭-reflexive (Rotation.rot R)))
    go⁺ : (∃ λ (Q⁺ : Polygon) → ∃ λ (q⁺ : Vec) → edges Q⁺ ↭ dropZero (clipped X) ×
           (∀ {x} → Conv (∈L (vertices _ (clipped X))) x → Conv (∈L (vertices q⁺ (edges Q⁺))) x) ×
           (∀ {x} → Conv (∈L (vertices q⁺ (edges Q⁺))) x → Conv (∈L (vertices _ (clipped X))) x)) →
      (∃ λ (Q⁻ : Polygon) → ∃ λ (q⁻ : Vec) → edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) ×
           (∀ {x} → Conv (∈L (vertices (add (Cut.q X) (scale (Cut.t X) (Cut.ed X))) (run X ++ neg (sumV (run X)) ∷ []))) x →
              Conv (∈L (vertices q⁻ (edges Q⁻))) x) ×
           (∀ {x} → Conv (∈L (vertices q⁻ (edges Q⁻))) x →
              Conv (∈L (vertices (add (Cut.q X) (scale (Cut.t X) (Cut.ed X))) (run X ++ neg (sumV (run X)) ∷ []))) x)) →
      O.CutWitness Z _ _
    go⁺ (Q⁺ , q⁺ , p⁺ , hf⁺ , hg⁺) (Q⁻ , q⁻ , p⁻ , hf⁻ , hg⁻) =
      planar-witness-NE X Z ss C ne cert p q pk qk line hull-geom Q⁺ Q⁻ q⁺ q⁻ pP p⁺ p⁻
        (λ m → hf⁺ (proj₂ (clipped-hull X) (gen⁺ m))) (λ m → gen⁺⁻ (proj₁ (clipped-hull X) (hg⁺ m)))
        (λ m → hf⁻ (proj₂ (cut-hull X) (gen⁻ m))) (λ m → gen⁻⁻ (proj₁ (cut-hull X) (hg⁻ m)))
        flat chord-d plus minus

  planar-witness-cut-seam-NE : ∀ {u} (Z : Subset n) (ss : Data.Vec.Base.Vec Sign n) (C : Subset n) (ne : Nonempty Z)
    (T : TOrderedRotation (PlanarModelNE.poly M (Z ∪ C)) u) {c p₀}
    (X : Cut u c p₀ (Rotation.D (SortedRotation.base (TOrderedRotation.sorted T)))
                    (Rotation.U (SortedRotation.base (TOrderedRotation.sorted T)))) →
    (SL : SH.SignLink pts u c ss) (MS : SH.SeamSites pts u c ss SL Z C (x₁ X) (x₂ X)) →
    (whole⁺ : ∀ {p} → sites pts (Z ∪ C) p →
       Conv (∈L (vertices p₀ (Rotation.D (SortedRotation.base (TOrderedRotation.sorted T)) ++ Rotation.U (SortedRotation.base (TOrderedRotation.sorted T))))) p) →
    (whole⁻ : ∀ {p} → p ∈ₗ vertices p₀ (Rotation.D (SortedRotation.base (TOrderedRotation.sorted T)) ++ Rotation.U (SortedRotation.base (TOrderedRotation.sorted T))) →
       Conv (sites pts (Z ∪ C)) p) →
    (cert : ∀ {z} → z ∈ C → O.St.Hull Z z) (p q : Fin n)
    (pk : p ∈ meet ss Z C) (qk : q ∈ meet ss Z C)
    (line : ∀ {z} → z ∈ meet ss Z C → O.St.Between p z q) →
    (hull-geom : ∀ {Z′ z} → O.St.Hull Z′ z → Conv (sites pts Z′) (pts z)) →
    (∀ {l} → LengthLaws.IsLen L (sumV (run X)) l → w M G L S D H ℓ isℓ total (meet ss Z C) ≡ l) →
    LengthLaws.IsLen L (sumV (run X)) (O.St.d p q) →
    ∀ {Z⁺ Z⁻} → Z⁺ ≡ closedSide⁺ ss Z C → Z⁻ ≡ closedSide⁻ ss Z C → O.CutWitness Z Z⁺ Z⁻
  planar-witness-cut-seam-NE Z ss C ne T X SL MS whole⁺ whole⁻ cert p q pk qk line hull-geom =
    planar-witness-cut-gen-NE Z ss C ne T X cert p q pk qk line hull-geom
      P.plus-⊆ P.plus-⊇ Mi.minus-⊆ Mi.minus-⊇
    where
    module P = SH.Plus pts _ _ ss SL Z C X
      (Rotation.falling (SortedRotation.base (TOrderedRotation.sorted T)))
      (Rotation.rising (SortedRotation.base (TOrderedRotation.sorted T)))
      (SortedRotation.D-sorted (TOrderedRotation.sorted T)) (SortedRotation.U-sorted (TOrderedRotation.sorted T))
      (ZeroOrder.U-zero (TOrderedRotation.zeros T)) (ZeroOrder.D-zero (TOrderedRotation.zeros T)) MS whole⁺ whole⁻
    module Mi = SH.Minus pts _ _ ss SL Z C X
      (Rotation.falling (SortedRotation.base (TOrderedRotation.sorted T)))
      (Rotation.rising (SortedRotation.base (TOrderedRotation.sorted T)))
      (SortedRotation.D-sorted (TOrderedRotation.sorted T)) (SortedRotation.U-sorted (TOrderedRotation.sorted T))
      (ZeroOrder.U-zero (TOrderedRotation.zeros T)) (ZeroOrder.D-zero (TOrderedRotation.zeros T)) MS whole⁺ whole⁻

