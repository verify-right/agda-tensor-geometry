{-# OPTIONS --safe --without-K #-}
-- The width fields of NodeGeom (Arithmetic.PointCutNode) from the width of a mask.
--
-- Eto, The Integers We Thought We Knew, Lemma A.8 and Lemma A.9:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- With w = Arithmetic.WidthMask.wMask (positions `lookup pts`, a length
-- function ℓ on a group G of lengths), the fields
--
--   hull-w   w (Z ∪ C) ≡ w Z                from WidthMask.wMask-hull,
--   flat-w   w (meet) ≡ d p q               from WidthMask.wMask-flat,
--   w⁺, w⁻   w Z± ≡ w Y±                    from WidthMask.wMask-≈ʰ,
--   widths   w Z⁺ + w Z⁻ ≡ w (Z ∪ C) + w K  from WidthMask.Cutting.wMask-cut,
--
-- are theorems of `nodeGeom-of`. The remaining input is `NodeGeomHyp`:
--
--   price-law     hull-geom      every Hull certificate places the site in the convex
--                                hull of the positions (the Euclidean price law with
--                                strict convexity; not implied by an ℓ¹ price)
--                 between-geom   Between p z q places z in the segment [p, q]
--                 price          d p q is the length of pts q − pts p
--   geometry      cert, line, hull⁺, hull⁻   as in NodeGeom
--   cut data      a cut of the walk of a polygon of Z ∪ C and polygons of the closed
--                 sides (the hypotheses of WidthMask.Cutting.wMask-cut), with the
--                 chord of the walk equal to pts q − pts p.
-- The length of every vector (`total : ∀ v → ∃ a, IsLen L v a`) is a parameter, as in WidthMask.Cutting.
open import Data.Nat.Base using (ℕ)
module Arithmetic.NodeGeomWidth {N : ℕ} where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipWidthCut using () renaming (sites to msites)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.CutMasks using (closedSide⁺; closedSide⁻; meet)
open import Arithmetic.CutTreeSides using (Y⁺-⊆; Y⁻-⊆)
open import Arithmetic.CutTreeMeasure using () renaming (Y⁺ to Y⁺ᵐ; Y⁻ to Y⁻ᵐ)
open import Arithmetic.CutTreeValidG {N} using (module OnTreesG)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.Intersecting {N} using (module Prices)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PointCutFlatten
open import Arithmetic.PointCutNode {N} using (module Geom)
open import Arithmetic.PointCutTree
open import Arithmetic.PointUniverse
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Polygon; edges; vertices; neg)
import Arithmetic.ProjectionChain as PC
import Arithmetic.WidthMask as WM
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; _∪_; Nonempty; _⊆_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∩q⁺)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ)
open import Data.Sum.Base using (inj₂)
open import Data.Vec.Base using (Vec; lookup)
import Data.Vec.Base as Vec
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem)

private
  Mask = Subset N
  Site = Fin N

module Over (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δ : Mask → V)
  (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0#)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (pts : Vec Point N) where

  private
    P : Fin N → Point
    P = lookup pts
    module W = WM P
    w : Mask → V
    w = W.wMask G L S D H ℓ isℓ
    module WC = W.Cutting G L S D H ℓ isℓ total

  open Geom G δ sub point grows cancel w
  open T.O.St using (Hull; Between; d)

  -- Chord, cut and polygons for the width identity.
  record CutData (Z⁺ Z⁻ Zc K : Mask) (chord : Point) : Set where
    field
      {u} : PC.Vec
      {c} : ℚ
      {p₀} : Point
      {D′ U′} : List PC.Vec
      X : Cut u c p₀ D′ U′
      Q⁺ Q⁻ Qc : Polygon
      q⁺ q⁻ qc : PC.Vec
      pc : edges Qc ↭ D′ ++ U′
      p⁺ : edges Q⁺ ↭ dropZero (Arithmetic.ClipPerimeter.clipped X)
      p⁻ : edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ [])
      f⁺ : ∀ {x} → Conv (msites P Z⁺) x → Conv (∈L (vertices q⁺ (edges Q⁺))) x
      g⁺ : ∀ {x} → Conv (∈L (vertices q⁺ (edges Q⁺))) x → Conv (msites P Z⁺) x
      f⁻ : ∀ {x} → Conv (msites P Z⁻) x → Conv (∈L (vertices q⁻ (edges Q⁻))) x
      g⁻ : ∀ {x} → Conv (∈L (vertices q⁻ (edges Q⁻))) x → Conv (msites P Z⁻) x
      fc : ∀ {x} → Conv (msites P Zc) x → Conv (∈L (vertices qc (edges Qc))) x
      gc : ∀ {x} → Conv (∈L (vertices qc (edges Qc))) x → Conv (msites P Zc) x
      chord-eq : sumV (run X) ≡ chord

  -- The exact hypotheses from which the fields of NodeGeom follow.
  record NodeGeomHyp {Z : List Point} (c : PCut Z) (p q : Site) : Set where
    private
      Zm = maskOf pts Z
      C = maskOf pts (PCut.E c)
      ss = Vec.map (PCut.sg c) pts
    field
      hull-geom : ∀ {Z′ z} → Hull Z′ z → Conv (msites P Z′) (P z)
      between-geom : ∀ {z} → Between p z q → Conv (∈L (P p ∷ P q ∷ [])) (P z)
      price : LengthLaws.IsLen L (diff (P q) (P p)) (d p q)
      pk : p ∈ meet ss Zm C
      qk : q ∈ meet ss Zm C
      cert : ∀ {z} → z ∈ C → Hull Zm z
      line : ∀ {z} → z ∈ meet ss Zm C → Between p z q
      hull⁺ : ∀ {z} → z ∈ closedSide⁺ ss Zm C → Hull (Y⁺ᵐ ss Zm C) z
      hull⁻ : ∀ {z} → z ∈ closedSide⁻ ss Zm C → Hull (Y⁻ᵐ ss Zm C) z
      cut : CutData (closedSide⁺ ss Zm C) (closedSide⁻ ss Zm C) (Zm ∪ C) (meet ss Zm C) (diff (P q) (P p))

  -- C ⊆ meet: the new sites lie on both closed sides.
  C⊆meet : ∀ (ss : Vec.Vec _ N) (Zm C : Mask) → C ⊆ meet ss Zm C
  C⊆meet ss Zm C m = x∈p∩q⁺ (x∈p∪q⁺ (inj₂ m) , x∈p∪q⁺ (inj₂ m))

  -- The width fields of NodeGeom, from the hypotheses.
  nodeGeom-of : ∀ {Z : List Point} (c : PCut Z) (p q : Site) → NodeGeomHyp c p q →
    Nonempty (maskOf pts Z) →
    Nonempty (Y⁺ᵐ (Vec.map (PCut.sg c) pts) (maskOf pts Z) (maskOf pts (PCut.E c))) →
    Nonempty (Y⁻ᵐ (Vec.map (PCut.sg c) pts) (maskOf pts Z) (maskOf pts (PCut.E c))) →
    NodeGeom pts c p q
  nodeGeom-of {Z} c p q h ne ne⁺ ne⁻ = record
    { cert = cert ; line = line ; widths = widths ; hull-w = hull-w ; flat-w = flat-w
    ; hull⁺ = hull⁺ ; hull⁻ = hull⁻ ; w⁺ = w⁺ ; w⁻ = w⁻ }
    where
    open NodeGeomHyp h
    open CutData cut using (X; Q⁺; Q⁻; Qc; q⁺; q⁻; qc; pc; p⁺; p⁻; f⁺; g⁺; f⁻; g⁻; fc; gc; chord-eq)
    Zm = maskOf pts Z
    C = maskOf pts (PCut.E c)
    ss = Vec.map (PCut.sg c) pts
    K = meet ss Zm C

    ne-Zc : Nonempty (Zm ∪ C)
    ne-Zc = proj₁ ne , x∈p∪q⁺ (Data.Sum.Base.inj₁ (proj₂ ne))
    ne-Z⁺ : Nonempty (closedSide⁺ ss Zm C)
    ne-Z⁺ = proj₁ ne⁺ , Y⁺-⊆ ss Zm C C (C⊆meet ss Zm C) (proj₂ ne⁺)
    ne-Z⁻ : Nonempty (closedSide⁻ ss Zm C)
    ne-Z⁻ = proj₁ ne⁻ , Y⁻-⊆ ss Zm C C (C⊆meet ss Zm C) (proj₂ ne⁻)

    -- Sites that lie in the hull of Y lie in its hull as site sets.
    hull-in : ∀ {X Y : Mask} → (∀ {z} → z ∈ X → Hull Y z) →
      ∀ {x} → Conv (msites P X) x → Conv (msites P Y) x
    hull-in hx c = conv-idem (conv-mono (λ { (i , m , refl) → hull-geom (hx m) }) c)

    hull-w : w (Zm ∪ C) ≡ w Zm
    hull-w = W.wMask-hull G L S D H ℓ isℓ Zm C ne (λ m → hull-geom (cert m))

    w⁺ : w (closedSide⁺ ss Zm C) ≡ w (Y⁺ᵐ ss Zm C)
    w⁺ = W.wMask-≈ʰ G L S D H ℓ isℓ ne-Z⁺ ne⁺
      (hull-in hull⁺ , conv-mono (λ { (i , m , e) → i , Y⁺-⊆ ss Zm C C (C⊆meet ss Zm C) m , e }))

    w⁻ : w (closedSide⁻ ss Zm C) ≡ w (Y⁻ᵐ ss Zm C)
    w⁻ = W.wMask-≈ʰ G L S D H ℓ isℓ ne-Z⁻ ne⁻
      (hull-in hull⁻ , conv-mono (λ { (i , m , e) → i , Y⁻-⊆ ss Zm C C (C⊆meet ss Zm C) m , e }))

    -- The seam K has the hull of the segment [P p, P q], so its width is the chord length.
    flat : ∀ {l} → LengthLaws.IsLen L (diff (P q) (P p)) l → w K ≡ l
    flat le = W.wMask-flat G L S D H ℓ isℓ (p , pk) (P p) (P q)
      (λ c → conv-idem (conv-mono (λ { (i , m , refl) → between-geom (line m) }) c))
      (conv-mono (λ { (here refl) → p , pk , refl ; (there (here refl)) → q , qk , refl }))
      le

    flat-w : w K ≡ d p q
    flat-w = flat price

    widths : w (closedSide⁺ ss Zm C) + w (closedSide⁻ ss Zm C) ≡ w (Zm ∪ C) + w K
    widths = WC.wMask-cut X (closedSide⁺ ss Zm C) (closedSide⁻ ss Zm C) (Zm ∪ C) K
      ne-Z⁺ ne-Z⁻ ne-Zc Q⁺ Q⁻ Qc q⁺ q⁻ qc pc p⁺ p⁻ f⁺ g⁺ f⁻ g⁻ fc gc
      (λ le → flat (subst (λ v → LengthLaws.IsLen L v _) chord-eq le))

  -- The node of the mask cut of a point cut with seam list [x₁, x₂]: the combinatorial
  -- fields come from PointCutNode.node-of, the width fields from `nodeGeom-of`.
  node-of-width : (inj : ∀ i j → lookup pts i ≡ lookup pts j → i ≡ j)
    {Z : List Point} (c : PCut Z) (cov : Covers pts Z) (x₁ x₂ : Point) (eq : PCut.E c ≡ x₁ ∷ x₂ ∷ [])
    (covE : Covers pts (PCut.E c)) →
    NodeGeomHyp c (proj₁ (covE (subst (x₁ ∈ˡ_) (sym eq) (here refl))))
                  (proj₁ (covE (subst (x₂ ∈ˡ_) (sym eq) (there (here refl))))) →
    T.Node (mask-cut pts inj c cov)
  node-of-width inj c cov x₁ x₂ eq covE h =
    node-of pts inj c cov x₁ x₂ eq covE
      (nodeGeom-of c _ _ h (ne-Z pts inj c cov) (ne⁺-of pts inj c cov) (ne⁻-of pts inj c cov))
