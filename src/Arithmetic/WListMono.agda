{-# OPTIONS --safe --without-K #-}
-- Monotonicity of the hull width wL (Arithmetic.WListPrice) for lists whose hull is not a segment.
--
-- Let A ⊆ B be nonempty lists of points and let the vertices Z of the hull polygon of A
-- not be collinear. Then Hull A ⊆ Hull B and Arithmetic.ClipChain.per-monoΛ gives
-- Per(A) ≤ Per(B) in every length structure with lengths of the finitely many vectors N
-- it lists. Here every vector has a length (ℓ, isℓ), so
--
--   Theorem `wL-mono`.  wL A ≤ wL B,
--
-- where wL = ½ ⊙ Per is the half-perimeter of the hull polygon.
--
-- Hypothesis `HalfMono`: x ≤ y → ½ ⊙ x ≤ ½ ⊙ y. It does not follow from the laws of an ordered
-- abelian group with a rational scaling (the cone {0} ∪ (1,∞) ⊂ ℚ is closed under addition and
-- contains 1.2 = 0.6 + 0.6 but not 0.6); it holds in ℚ and in every ordered domain.
-- The collinear case (the hull of A is a segment or a point) is not treated here.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)
module Arithmetic.WListMono
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

open import Arithmetic.ClipChain using (per-monoΛ)
open import Arithmetic.ClipStep using (Hull)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.PolygonWidth using (width)
open import Arithmetic.ClipPerimeter using (Has)
open import Arithmetic.ClipPerimeter using (all-has)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon; hullPolygon-vertices)
open import Arithmetic.LenStr using (LenStr)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PolygonWidth using (R27-polygon)
open import Arithmetic.ProjectionChain using (vertices; edges; Polygon; Vec)
import Arithmetic.WListPrice as WLP
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_; _×_; ∃; proj₁; proj₂)
import Data.Rational.Base as R
open import Relation.Binary.PropositionalEquality using (_≡_; subst₂; sym)

open Calc QPlane using (gen)
open OrderedAbelianGroup G using (_≤_)
open Scaling S using (_⊙_)
open WLP G L S D H ℓ isℓ using (wL)

-- The structure of lengths of the module parameters.
Λ : LenStr
Λ = record { G = G ; L = L ; S = S ; H = H }

HalfMono : Set
HalfMono = ∀ {x y} → x ≤ y → (R.½ ⊙ x) ≤ (R.½ ⊙ y)

-- The vertices of the hull polygon of a ∷ as.
Zs : ∀ a as → List Point
Zs a as = vertices (HullRep.base (hullPolygon a as)) (edges (HullRep.poly (hullPolygon a as)))

-- Generic in the polygons, so that no hull polygon is evaluated.
width-mono : HalfMono → ∀ (P : Polygon) (p : Vec) (Q : Polygon) (q : Vec) →
  (nc : NonCollinear (vertices p (edges P))) →
  (incl : ∀ {z} → z ∈ vertices p (edges P) → Hull Q q z) →
  width G L S D ℓ isℓ P ≤ width G L S D ℓ isℓ Q
width-mono half P p Q q nc incl = go (proj₂ (per-monoΛ P p Q q nc incl))
  where
  go : ∀ {N} → (∀ (Λ′ : LenStr) → All (Has (LenStr.G Λ′) (LenStr.L Λ′)) N →
         ∃ λ pP → ∃ λ pQ → Per (LenStr.G Λ′) (LenStr.L Λ′) (edges P) pP ×
           Per (LenStr.G Λ′) (LenStr.L Λ′) (edges Q) pQ × OrderedAbelianGroup._≤_ (LenStr.G Λ′) pP pQ) →
       width G L S D ℓ isℓ P ≤ width G L S D ℓ isℓ Q
  go {N} pm with pm Λ (all-has G L (λ v → ℓ v , isℓ v) N)
  ... | pP , pQ , PP , PQ , le =
    subst₂ _≤_ (sym (R27-polygon G L S D ℓ isℓ P PP)) (sym (R27-polygon G L S D ℓ isℓ Q PQ)) (half le)

-- Theorem. For lists a∷as ⊆ b∷bs whose hull polygon vertices are not collinear,
-- the half-perimeter of the hull does not decrease.
wL-mono : HalfMono → ∀ a as b bs → NonCollinear (Zs a as) →
  (∀ {z} → z ∈ (a ∷ as) → z ∈ (b ∷ bs)) → wL (a ∷ as) ≤ wL (b ∷ bs)
wL-mono half a as b bs nc sub = width-mono half
  (HullRep.poly (hullPolygon a as)) (HullRep.base (hullPolygon a as))
  (HullRep.poly (hullPolygon b bs)) (HullRep.base (hullPolygon b bs)) nc
  (λ m → HullRep.to (hullPolygon b bs) (gen (sub (hullPolygon-vertices a as m))))
