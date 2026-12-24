{-# OPTIONS --safe --without-K #-}
-- The planar width model on nonempty site masks.
--
-- Arithmetic.ClipWidthCut.PlanarModel asks for a polygon whose vertex hull is
-- the hull of the sites of every mask, the empty mask included. That cannot
-- hold: a polygon walk has a start vertex, so its vertex hull is nonempty,
-- while the convex hull of no points is empty (`conv-empty`). `PlanarModel→⊥`
-- records this: no model exists over any point family.
--
-- `PlanarModelNE` asks for the hull equality of nonempty masks only.
--
--   hullModel-vertices the vertices of hullModel X are the points of X (X nonempty);
--   hullModel          the instance, from Arithmetic.HullPolygon.hullPolygon on
--                      the list of points of the mask (nullP for the empty mask);
--   w-poly-NE          w X = width Q for every polygon Q with the hull of the
--                      sites of X; for X = ∅ the hypothesis is contradictory;
--   w-hull-NE          equal hulls of nonempty masks give equal widths;
--   hull-w-planar-NE   CutWitness.hull-w for Z ≠ ∅;
--   widths-clip-NE     w Z⁺ + w Z⁻ ≡ w (Z ∪ C) + w K, as widths-clip.
module Arithmetic.PlanarModelNE where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ClipWidthCut using (sites; _≈ʰ_; hull-add)
open import Arithmetic.ClipWidthPolygons using (clip-width-polygons)
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon; hullPolygon-vertices)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.MaskMembers
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonBody using (nullP)
open import Arithmetic.PolygonHullWidth using (width-hull)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.PolygonWidth using (width)
open import Arithmetic.ProjectionChain using (Polygon; edges; Vec; vertices; neg)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using () renaming (⊥ to Void; ⊥-elim to Void-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; Nonempty; _∈_; _∪_) renaming (⊥ to ∅)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; ∉⊥; nonempty?)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (0ℚ)
open import Data.Product.Base using (Σ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem; conv-empty)

-- The start point of a walk is a vertex.
start-in : ∀ q es → q ∈ˡ vertices q es
start-in q [] = here refl
start-in q (e ∷ es) = here refl

module _ {n : ℕ} (pts : Fin n → Point) where
  private Mask = Subset n

  -- A polygon for every site set, with the vertex hull equal to the site hull
  -- when the mask is nonempty.
  record PlanarModelNE : Set where
    field
      poly : Mask → Polygon
      base : Mask → Vec
      to   : ∀ {X x} → Nonempty X → Conv (sites pts X) x → Conv (∈L (vertices (base X) (edges (poly X)))) x
      from : ∀ {X x} → Nonempty X → Conv (∈L (vertices (base X) (edges (poly X)))) x → Conv (sites pts X) x

  -- The start vertex of a walk lies in its vertex hull, so no polygon has the
  -- hull of the empty site set.
  no-empty-hull : ∀ (Q : Polygon) (q : Vec) →
    (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (sites pts ∅) x) → Void
  no-empty-hull Q q g = conv-empty (conv-mono (λ { (i , m , _) → Void-elim (∉⊥ m) }) (g (gen (start-in q (edges Q)))))

  -- The old model, which demands the equality for the empty mask, has no instance.
  PlanarModel→⊥ : (poly : Mask → Polygon) (base : Mask → Vec) →
    (∀ {X x} → Conv (∈L (vertices (base X) (edges (poly X)))) x → Conv (sites pts X) x) → Void
  PlanarModel→⊥ poly base from = no-empty-hull (poly ∅) (base ∅) from

  -- A mask that is not nonempty has no sites.
  not-ne : ∀ {X} → (Nonempty X → Void) → ∀ {x} → sites pts X x → Void
  not-ne ¬ne (i , m , _) = ¬ne (i , m)

------------------------------------------------------------------------
-- The instance from hullPolygon.

private
  polyL : List Point → Polygon
  polyL [] = nullP
  polyL (x ∷ xs) = HullRep.poly (hullPolygon x xs)

  baseL : List Point → Vec
  baseL [] = 0ℚ , 0ℚ
  baseL (x ∷ xs) = HullRep.base (hullPolygon x xs)

  repL : ∀ L {y} → y ∈ˡ L →
    (∀ {x} → Conv (∈L L) x → Conv (∈L (vertices (baseL L) (edges (polyL L)))) x) ×
    (∀ {x} → Conv (∈L (vertices (baseL L) (edges (polyL L)))) x → Conv (∈L L) x)
  repL [] ()
  repL (x ∷ xs) _ = HullRep.to (hullPolygon x xs) , HullRep.from (hullPolygon x xs)

module _ {n : ℕ} (pts : Fin n → Point) where
  hullModel : PlanarModelNE pts
  hullModel = record
    { poly = λ X → polyL (members pts X)
    ; base = λ X → baseL (members pts X)
    ; to = λ { {X} (i , i∈) c → proj₁ (r X i i∈) (conv-idem (conv-mono (λ s → gen (sites-members pts X s)) c)) }
    ; from = λ { {X} (i , i∈) c → conv-idem (conv-mono (λ m → gen (members-sites pts X m)) (proj₂ (r X i i∈) c)) }
    }
    where
    r : ∀ X i → i ∈ X → _
    r X i i∈ = repL (members pts X) (sites-members pts X (i , i∈ , refl))

private
  vertices-L : ∀ L x xs → L ≡ x ∷ xs → ∀ {v} → v ∈ˡ vertices (baseL L) (edges (polyL L)) → v ∈ˡ L
  vertices-L .(x ∷ xs) x xs refl m = hullPolygon-vertices x xs m

-- The vertices of the polygon of a nonempty mask are its sites.
hullModel-vertices : ∀ {n : ℕ} (pts : Fin n → Point) {X : Subset n} → Nonempty X →
  ∀ {v} → v ∈ˡ vertices (PlanarModelNE.base (hullModel pts) X) (edges (PlanarModelNE.poly (hullModel pts) X)) →
  ∃ λ i → i ∈ X × pts i ≡ v
hullModel-vertices pts {X} ne m with members-nonempty pts X ne
... | x , xs , eq = members-sites pts X (vertices-L (members pts X) x xs eq m)

module _ {n : ℕ} {pts : Fin n → Point} (M : PlanarModelNE pts)
         (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
         (D : DistribOverSum G S) (H : Homogeneous G L S)
         (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
         (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where
  open PlanarModelNE M
  open OrderedAbelianGroup G

  -- The planar width model.
  w : Subset n → Carrier
  w X = width G L S D ℓ isℓ (poly X)

  -- Equal hulls of nonempty masks give equal widths.
  w-hull-NE : ∀ {X Y} → Nonempty X → Nonempty Y → _≈ʰ_ pts X Y → w X ≡ w Y
  w-hull-NE {X} {Y} nx ny (f , g) = width-hull {poly X} {base X} {poly Y} {base Y}
    (λ c → to ny (f (from nx c))) (λ c → to nx (g (from ny c))) G L S D ℓ isℓ H

  -- A polygon Q with the hull of the sites of X has the width of X. For X = ∅ the
  -- hypotheses are contradictory.
  w-poly-NE : ∀ {X} (Q : Polygon) (q : Vec) →
    (∀ {x} → Conv (sites pts X) x → Conv (∈L (vertices q (edges Q))) x) →
    (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (sites pts X) x) →
    w X ≡ width G L S D ℓ isℓ Q
  w-poly-NE {X} Q q f g = go (nonempty? X)
    where
    go : Dec (Nonempty X) → w X ≡ width G L S D ℓ isℓ Q
    go (yes ne) = width-hull {poly X} {base X} {Q} {q}
      (λ c → f (from ne c)) (λ c → to ne (g c)) G L S D ℓ isℓ H
    go (no ¬ne) = Void-elim (conv-empty (conv-mono (not-ne pts ¬ne) (g (gen (start-in q (edges Q))))))

  -- CutWitness.hull-w for Z ≠ ∅.
  hull-w-planar-NE : ∀ Z C → Nonempty Z → (∀ {z} → z ∈ C → Conv (sites pts Z) (pts z)) → w (Z ∪ C) ≡ w Z
  hull-w-planar-NE Z C ne@(i , i∈) inside =
    w-hull-NE (i , x∈p∪q⁺ (inj₁ i∈)) ne (hull-add pts Z C inside)

  -- The width identity for the two closed sides.
  widths-clip-NE : ∀ {u c p₀ D′ U′} (X : Cut u c p₀ D′ U′) (Z⁺ Z⁻ Zc K : Subset n)
    (Q⁺ Q⁻ : Polygon) (q⁺ q⁻ : Vec) →
    edges (poly Zc) ↭ D′ ++ U′ → edges Q⁺ ↭ dropZero (clipped X) → edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) →
    (∀ {x} → Conv (sites pts Z⁺) x → Conv (∈L (vertices q⁺ (edges Q⁺))) x) →
    (∀ {x} → Conv (∈L (vertices q⁺ (edges Q⁺))) x → Conv (sites pts Z⁺) x) →
    (∀ {x} → Conv (sites pts Z⁻) x → Conv (∈L (vertices q⁻ (edges Q⁻))) x) →
    (∀ {x} → Conv (∈L (vertices q⁻ (edges Q⁻))) x → Conv (sites pts Z⁻) x) →
    (∀ {l} → LengthLaws.IsLen L (sumV (run X)) l → w K ≡ l) →
    w Z⁺ + w Z⁻ ≡ w Zc + w K
  widths-clip-NE X Z⁺ Z⁻ Zc K Q⁺ Q⁻ q⁺ q⁻ pP p⁺ p⁻ f⁺ g⁺ f⁻ g⁻ flat =
    let l , C , eq = clip-width-polygons G L S D H ℓ isℓ total X (poly Zc) Q⁺ Q⁻ pP p⁺ p⁻
    in trans (cong₂ _+_ (w-poly-NE Q⁺ q⁺ f⁺ g⁺) (w-poly-NE Q⁻ q⁻ f⁻ g⁻))
         (trans eq (cong₂ _+_ refl (sym (flat C))))
