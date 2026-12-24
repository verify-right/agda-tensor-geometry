{-# OPTIONS --safe --without-K #-}
-- Planar width model and the cutting witness (Eto A.6(c), planar case).
--
-- Sites are points `pts i` of ℚ². A `PlanarModel` assigns to every site set X
-- an angle-sorted Polygon whose vertex hull is the convex hull of the sites of
-- X. The width model is w X = width (poly X), half the perimeter of that
-- polygon (Arithmetic.PolygonWidth).
--
--   w-hull            equal site hulls give equal widths
--                     (Arithmetic.PolygonHullWidth.width-hull);
--   hull-w-planar     adding sites inside the hull of Z does not change w, so
--                     CutWitness.hull-w holds when C ⊆ conv Z;
--   widths-clip       the clipped pieces of Arithmetic.ClipWidthPolygons give
--                     w(Z⁺) + w(Z⁻) ≡ w(Z ∪ C) + w(K);
--   planar-witness    a CutWitness whose `widths`, `hull-w`, `flat-w` come from
--                     the planar data.
--
-- What `planar-witness` still assumes, beyond the combinatorial fields of
-- CutWitness (ss, C, ne, cert, p, q, pk, qk, line, plus, minus):
--
--   (G) hull-geom  an abstract hull certificate Hull Z z places pts z in conv Z
--                  (a segment certificate Between p z q puts pts z on the
--                  segment pts p pts q; true for the Euclidean metric);
--   (A) a cut of the walk of poly (Z ∪ C) and polygons Q⁺, Q⁻ with the edges of
--                  the clipped and the cut-off walk (up to permutation) whose
--                  vertex hulls are the hulls of the sites of the two closed
--                  sides. Constructing Q⁺, Q⁻ from the clipped walk needs the
--                  cyclic angular order of the clipped walk, which is not yet
--                  formalised; Arithmetic.ClipHull gives the vertex set;
--   (K) flatness   width (poly K) ≡ ‖chord‖ for the seam K = meet.
module Arithmetic.ClipWidthCut where

open import Arithmetic.ClipCutIdentity using (clip-width-identity)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ClipWidthPolygons using (clip-width-polygons)
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonHullWidth using (HullIncl; width-hull)
open import Arithmetic.PolygonWidth using (width)
open import Arithmetic.ProjectionChain using (Polygon; edges; Vec; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _∪_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using () renaming (zero to lzero)
open import Data.List.Base using (List; _++_; _∷_; [])
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (neg)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem)

module _ {n : ℕ} (pts : Fin n → Point) where
  private Mask = Subset n

  -- The points of the sites in X.
  sites : Mask → Point → Set
  sites X x = ∃ λ i → i ∈ X × pts i ≡ x

  -- A polygon for every site set, with the vertex hull equal to the site hull.
  record PlanarModel : Set where
    field
      poly : Mask → Polygon
      base : Mask → Vec
      to   : ∀ {X x} → Conv (sites X) x → Conv (∈L (vertices (base X) (edges (poly X)))) x
      from : ∀ {X x} → Conv (∈L (vertices (base X) (edges (poly X)))) x → Conv (sites X) x

  -- Site sets with equal hulls.
  _≈ʰ_ : Mask → Mask → Set
  X ≈ʰ Y = (∀ {x} → Conv (sites X) x → Conv (sites Y) x) × (∀ {x} → Conv (sites Y) x → Conv (sites X) x)

  -- Adding sites inside the hull does not change the hull.
  hull-add : ∀ (Z C : Mask) → (∀ {z} → z ∈ C → Conv (sites Z) (pts z)) → (Z ∪ C) ≈ʰ Z
  hull-add Z C inside = to , from
    where
    ⊆ : ∀ {x} → sites (Z ∪ C) x → Conv (sites Z) x
    ⊆ (i , m , refl) with x∈p∪q⁻ Z C m
    ... | inj₁ mZ = gen (i , mZ , refl)
    ... | inj₂ mC = inside mC
    to : ∀ {x} → Conv (sites (Z ∪ C)) x → Conv (sites Z) x
    to c = conv-idem (conv-mono ⊆ c)
    from : ∀ {x} → Conv (sites Z) x → Conv (sites (Z ∪ C)) x
    from = conv-mono (λ { (i , m , e) → i , x∈p∪q⁺ (inj₁ m) , e })

module _ {n : ℕ} {pts : Fin n → Point} (M : PlanarModel pts)
         (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
         (D : DistribOverSum G S) (H : Homogeneous G L S)
         (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
         (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where
  open PlanarModel M
  open OrderedAbelianGroup G

  -- The planar width model.
  w : Subset n → Carrier
  w X = width G L S D ℓ isℓ (poly X)

  -- Equal site hulls give equal widths.
  w-hull : ∀ {X Y} → _≈ʰ_ pts X Y → w X ≡ w Y
  w-hull {X} {Y} (f , g) = width-hull {poly X} {base X} {poly Y} {base Y}
    (λ c → to (f (from c))) (λ c → to (g (from c))) G L S D ℓ isℓ H

  -- CutWitness.hull-w for a planar model.
  hull-w-planar : ∀ Z C → (∀ {z} → z ∈ C → Conv (sites pts Z) (pts z)) → w (Z ∪ C) ≡ w Z
  hull-w-planar Z C inside = w-hull (hull-add pts Z C inside)

  -- The polygon of X has the width of any polygon with the same hull.
  w-poly : ∀ {X} (Q : Polygon) (q : Vec) →
    (∀ {x} → Conv (sites pts X) x → Conv (∈L (vertices q (edges Q))) x) →
    (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (sites pts X) x) →
    w X ≡ width G L S D ℓ isℓ Q
  w-poly {X} Q q f g = width-hull {poly X} {base X} {Q} {q}
    (λ c → f (from c)) (λ c → to (g c)) G L S D ℓ isℓ H

  -- The width identity for the two closed sides.
  widths-clip : ∀ {u c p₀ D′ U′} (X : Cut u c p₀ D′ U′) (Z⁺ Z⁻ Zc K : Subset n)
    (Q⁺ Q⁻ : Polygon) (q⁺ q⁻ : Vec) →
    edges (poly Zc) ↭ D′ ++ U′ → edges Q⁺ ↭ dropZero (clipped X) → edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) →
    (∀ {x} → Conv (sites pts Z⁺) x → Conv (∈L (vertices q⁺ (edges Q⁺))) x) →
    (∀ {x} → Conv (∈L (vertices q⁺ (edges Q⁺))) x → Conv (sites pts Z⁺) x) →
    (∀ {x} → Conv (sites pts Z⁻) x → Conv (∈L (vertices q⁻ (edges Q⁻))) x) →
    (∀ {x} → Conv (∈L (vertices q⁻ (edges Q⁻))) x → Conv (sites pts Z⁻) x) →
    (∀ {l} → LengthLaws.IsLen L (sumV (run X)) l → w K ≡ l) →
    w Z⁺ + w Z⁻ ≡ w Zc + w K
  widths-clip X Z⁺ Z⁻ Zc K Q⁺ Q⁻ q⁺ q⁻ pP p⁺ p⁻ f⁺ g⁺ f⁻ g⁻ flat =
    combine (w-poly Q⁺ q⁺ f⁺ g⁺) (w-poly Q⁻ q⁻ f⁻ g⁻) flat
      (clip-width-polygons G L S D H ℓ isℓ total X (poly Zc) Q⁺ Q⁻ pP p⁺ p⁻)
    where
    -- Generic in the widths and the chord; instantiated at the cut through `X`.
    combine : ∀ {v a b a′ b′ z k} → a ≡ a′ → b ≡ b′ → (∀ {l} → LengthLaws.IsLen L v l → k ≡ l) →
      (∃ λ l → LengthLaws.IsLen L v l × (a′ + b′ ≡ z + l)) → a + b ≡ z + k
    combine ea eb flat (l , C , eq) = trans (cong₂ _+_ ea eb) (trans eq (cong₂ _+_ refl (sym (flat C))))
