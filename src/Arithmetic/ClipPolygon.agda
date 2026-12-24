{-# OPTIONS --safe --without-K #-}
-- Clipping a convex polygon by a half-plane: the chain inequality (R24).
--
-- Let P be a Polygon (Arithmetic.ProjectionChain), u a direction, c a level
-- and p a base point of the walk along edges P. Rotating the edge list to
-- start after the last block of one sign (Arithmetic.ClipRotate) gives a
-- closed walk D ++ U from p₀ = p + Σc, falling then rising in ⟨u,·⟩.
-- Theorem `polygon-clip` (Arithmetic.ClipDecomp): either every vertex of P has
-- ⟨u,·⟩ ≥ c, or every vertex has ⟨u,·⟩ < c, or the walk is cut at two crossing
-- edges. In the last case `polygon-clip-perimeter` says: over length laws
-- with total, homogeneous lengths, the clipped walk is closed and has
-- perimeter at most that of P.
--
-- Not covered: strictness of the inequality, and the identification of the
-- clipped walk with the boundary of the convex hull of the vertices of P in
-- the half-plane together with the two crossing points.
module Arithmetic.ClipPolygon where

open import Arithmetic.PointGroup using (add-comm; add-identityʳ)
open import Arithmetic.ClipDecomp
open import Arithmetic.ClipExit using (Walk)
open import Arithmetic.ClipPerimeter
open import Arithmetic.ClipRotate
open import Arithmetic.ClipWalk using (walk-total)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonPerimeter
open import Arithmetic.PolygonRotate using (rotate-closed)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; closed; vecSum; dot; vertices)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

private
  vecSum≡sumV : ∀ E → vecSum E ≡ sumV E
  vecSum≡sumV [] = refl
  vecSum≡sumV (e ∷ es) = cong (λ v → add e v) (vecSum≡sumV es)

-- The rotated walk is closed.
rotated-closed : ∀ P u → let R = rotation P u in sumV (Rotation.D R ++ Rotation.U R) ≡ (0ℚ , 0ℚ)
rotated-closed P u = trans (cong sumV (sym (Rotation.rot R)))
  (trans (sumV-++ (Rotation.d R) (Rotation.c R))
    (trans (add-comm (sumV (Rotation.d R)) (sumV (Rotation.c R)))
      (trans (sym (sumV-++ (Rotation.c R) (Rotation.d R)))
        (trans (cong sumV (sym (Rotation.split R)))
          (trans (sym (vecSum≡sumV (edges P))) (closed P))))))
  where R = rotation P u

-- The start of the rotated walk.
start : Polygon → Vec → Point → Point
start P u p = add p (sumV (Rotation.c (rotation P u)))

rotated-walk : ∀ P u p → Walk (start P u p) (Rotation.D (rotation P u) ++ Rotation.U (rotation P u)) (start P u p)
rotated-walk P u p = subst (Walk q _) (trans (cong (add q) (rotated-closed P u)) (add-identityʳ q)) (walk-total q _)
  where q = start P u p

-- The vertices of P are vertices of the rotated walk.
vertices-rotated : ∀ P u p {x} → x ∈ vertices p (edges P) →
  x ∈ vertices (start P u p) (Rotation.D (rotation P u) ++ Rotation.U (rotation P u))
vertices-rotated P u p m = subst (λ l → _ ∈ vertices (start P u p) l) (Rotation.rot R)
  (rotate-closed p (Rotation.c R) (Rotation.d R)
    (trans (cong sumV (sym (Rotation.split R))) (trans (sym (vecSum≡sumV (edges P))) (closed P)))
    (subst (λ l → _ ∈ vertices p l) (Rotation.split R) m))
  where R = rotation P u

-- Theorem (R24, geometry). A polygon is inside, outside or cut by ⟨u,·⟩ ≥ c.
polygon-clip : ∀ P u c p → ClipCases u c (start P u p) (Rotation.D (rotation P u)) (Rotation.U (rotation P u))
polygon-clip P u c p = clip-cases u c (start P u p) _ _ (rotated-walk P u p)
  (Rotation.falling (rotation P u)) (Rotation.rising (rotation P u))

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) where
  open OrderedAbelianGroup G
  open LengthLaws L

  per-split : ∀ {xs ys p} → Per G L (xs ++ ys) p →
    ∃ λ q → ∃ λ r → Per G L xs q × Per G L ys r × p ≡ q + r
  per-split {[]} P = 0# , _ , nil , P , sym (+-identityˡ _)
  per-split {e ∷ xs} (cons {a = a} l R) with per-split R
  ... | q , r , Q , S , eq = a + q , r , cons l Q , S , trans (cong (a +_) eq) (sym (+-assoc a q r))

  -- The perimeter does not depend on where the closed walk starts.
  per-rotate : ∀ {xs ys p} → Per G L (xs ++ ys) p → Per G L (ys ++ xs) p
  per-rotate {xs} {ys} P with per-split {xs} {ys} P
  ... | q , r , Q , S , eq = subst (Per G L (ys ++ xs)) (sym (trans eq (+-comm q r))) (per-++ G L S Q)

  module _ (S : Scaling G) (H : Homogeneous G L S) (total : ∀ v → ∃ λ a → IsLen v a) where

    -- The perimeter of the rotated walk is the perimeter of the polygon.
    -- Stated for arbitrary edge lists so that no rotation is normalised.
    private
      finish : ∀ {C DU es ds cs} → ds ++ cs ≡ DU → es ≡ cs ++ ds →
        (∃ λ pc → ∃ λ po → Per G L C pc × Per G L DU po × pc ≤ po) →
        ∃ λ pc → ∃ λ po → Per G L C pc × Per G L es po × pc ≤ po
      finish {ds = ds} {cs = cs} rot split (pc , po , Pc , Po , le) =
        pc , po , Pc ,
        subst (λ l → Per G L l po) (sym split)
          (per-rotate {xs = ds} {ys = cs} (subst (λ l → Per G L l po) (sym rot) Po)) , le

    -- Theorem (R24 chain inequality for polygons). If the polygon P is cut by
    -- ⟨u,·⟩ ≥ c, the clipped walk is closed and has perimeter at most the
    -- perimeter of P.
    polygon-clip-perimeter : ∀ P u c p →
      (X : Cut u c (start P u p) (Rotation.D (rotation P u)) (Rotation.U (rotation P u))) →
      sumV (clipped X) ≡ (0ℚ , 0ℚ) ×
      ∃ λ pc → ∃ λ po → Per G L (clipped X) pc × Per G L (edges P) po × pc ≤ po
    polygon-clip-perimeter P u c p X =
      trans (clipped-sum X) (rotated-closed P u) ,
      finish {ds = Rotation.d R} {cs = Rotation.c R} (Rotation.rot R) (Rotation.split R) (clip-perimeter G L S H total X)
      where R = rotation P u

