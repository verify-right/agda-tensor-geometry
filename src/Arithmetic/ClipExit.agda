{-# OPTIONS --safe --without-K #-}
-- First exit of an edge walk from a half-plane.
--
-- Let φ = ⟨u,·⟩ − c be an affine form and p a point with φ(p) ≥ 0, i.e.
-- ⟨u,p⟩ ≥ c. Walk from p along the edges E. Either every vertex stays in
-- {⟨u,·⟩ ≥ c} (`stays`), or there is a first edge e = a + b leaving it:
--
--   E = E₁ ++ e ∷ E₃,  the walk E₁ ends at q with ⟨u,q⟩ ≥ c, all earlier
--   vertices have ⟨u,·⟩ ≥ c, ⟨u,q + e⟩ < c, and a = t·e, b = (1−t)·e with
--   0 ≤ t ≤ 1 and ⟨u, q + a⟩ = c.
--
-- The point q + a is the crossing of the edge with the line ⟨u,·⟩ = c, the
-- same blended point as Arithmetic.CutIntersection.Cut. Replacing e by the
-- two collinear pieces a, b does not change the walk's vertices except for
-- the crossing, and is the first step in writing the clipped polygon as the
-- original edge list with one run replaced by its chord
-- (Arithmetic.ClipChord).
module Arithmetic.ClipExit where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.EdgeCrossing using (edge-crossing)
open import Arithmetic.EdgeCrossing public
  using (sub-pos; sub-nonNeg; ratio; dot-add; dot-scale; split-edge; cross-lem)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Arithmetic.WalkChange using (Change; stays; changes; module FirstChange; first-change)
open import Arithmetic.WalkChange public using (Walk; nil; cons)
open import Data.List.Base using (List; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _-_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_)

-- The first edge of the walk that leaves ⟨u,·⟩ ≥ c.
record Crossing (u : Vec) (c : ℚ) (p : Point) (E : List Vec) : Set where
  field
    E₁ E₃ : List Vec
    ed q  : Vec
    t     : ℚ
    walk    : Walk p E₁ q
    split   : E ≡ E₁ ++ ed ∷ E₃
    before  : All (c ≤_) (map (dot u) (vertices p E₁))
    inside  : c ≤ dot u q
    outside : dot u (add q ed) < c
    t≥0     : 0ℚ ≤ t
    t≤1     : t ≤ 1ℚ
    on-line : dot u (add q (scale t ed)) ≡ c
    pieces  : add (scale t ed) (scale (1ℚ - t) ed) ≡ ed

data Exit (u : Vec) (c : ℚ) (p : Point) (E : List Vec) : Set where
  stays : All (c ≤_) (map (dot u) (vertices p E)) → Exit u c p E
  exits : Crossing u c p E → Exit u c p E

first-exit : ∀ u c p E → c ≤ dot u p → Exit u c p E
first-exit u c p E h = from (first-change (λ x → c Q.≤? dot u x) p E h)
  where
  from : Change (λ x → c ≤ dot u x) p E → Exit u c p E
  from (stays all) = stays (map⁺ all)
  from (changes X) = exits record
    { E₁ = E₁ ; E₃ = E₃ ; ed = ed ; q = q ; t = t ; walk = walk ; split = split ; before = map⁺ before
    ; inside = holds ; outside = y<c ; t≥0 = proj₁ (proj₂ R) ; t≤1 = proj₁ (proj₂ (proj₂ R))
    ; on-line = proj₂ (proj₂ (proj₂ R)) ; pieces = split-edge t ed }
    where
    open FirstChange X
    y<c = Q.≰⇒> fails
    R = edge-crossing u q ed c (inj₁ (holds , y<c))
    t = proj₁ R
