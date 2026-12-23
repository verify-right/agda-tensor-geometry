{-# OPTIONS --safe --without-K #-}
-- Hull-level independence of the polygon width.
--
-- Two polygons P (walk from p) and Q (walk from q) have equal vertex hulls
-- when conv V_P = conv V_Q as point sets. The statement "equal vertex hulls
-- imply equal edge lists up to permutation" is false: splitting an edge into
-- two parallel halves leaves the hull unchanged. The correct statement uses
-- the normal form of Arithmetic.PolygonNormalEdges:
--
--   hull-A            equal vertex hulls ⇒ Σ|⟨u,eᵢ⟩| is equal for all u
--                     (it is twice the spread of ⟨u,·⟩ over the vertices);
--   normEdges-hull    equal vertex hulls ⇒ normEdges P ≡ normEdges Q
--                     (Arithmetic.ParallelUnique.strict-unique);
--   per-hull          equal vertex hulls ⇒ equal perimeters, for every
--                     homogeneous length (Per (edges P) p₁, Per (edges Q) p₂ ⇒ p₁ ≡ p₂);
--   width-hull        W = ½ ⊙ perimeter depends only on the vertex hull.
--
-- Reference: Schneider, Convex Bodies: The Brunn–Minkowski Theory, Section 4.2
-- (a polygon is determined by its support function; its edge in each direction
-- is the second difference of the support function).
module Arithmetic.PolygonHullWidth where

open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.ConvexCalculus
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.ParallelUnique using (A; strict-unique)
open import Arithmetic.PolygonNormalEdges
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.PolygonPerimeter using (Per; per-unique; module Width)
open import Arithmetic.PolygonWidth using (width; perF-Per)
open import Arithmetic.ProjectionChain
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (conv-bound; ∈L)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Product.Base using (_,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open Calc QPlane using (Conv; gen)

-- conv V_P ⊆ conv V_Q.
HullIncl : Polygon → Vec → Polygon → Vec → Set
HullIncl P p Q q = ∀ {x} → Conv (∈L (vertices p (edges P))) x → Conv (∈L (vertices q (edges Q))) x

private
  dot-neg : ∀ u x → dot (neg u) x ≡ - dot u x
  dot-neg (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
    where
    lem : ∀ u₁ u₂ x₁ x₂ → (- u₁) * x₁ + (- u₂) * x₂ ≡ - (u₁ * x₁ + u₂ * x₂)
    lem = solve-∀

  negle : ∀ {a b} → - a ≤ - b → b ≤ a
  negle {a} {b} h = subst₂ _≤_ (inv b) (inv a) (Q.neg-antimono-≤ h)
    where
    inv : ∀ x → - (- x) ≡ x
    inv = solve-∀

max-incl : ∀ {P p Q q} → HullIncl P p Q q → ∀ u → maxProj P u p ≤ maxProj Q u q
max-incl {P} {p} {Q} {q} inc u with maxProj-attained P u p
... | v , v∈ , eq = subst (_≤ maxProj Q u q) eq
  (conv-bound u (λ {w} w∈ → lookup (maxProj-bound Q u q) w∈) (inc (gen v∈)))

min-incl : ∀ {P p Q q} → HullIncl P p Q q → ∀ u → minProj Q u q ≤ minProj P u p
min-incl {P} {p} {Q} {q} inc u with minProj-attained P u p
... | v , v∈ , eq = subst (minProj Q u q ≤_) eq (negle (subst (_≤ - minProj Q u q) (dot-neg u v) ub))
  where
  ub : dot (neg u) v ≤ - minProj Q u q
  ub = conv-bound (neg u) (λ {w} w∈ → subst (_≤ - minProj Q u q) (sym (dot-neg u w))
         (Q.neg-antimono-≤ (lookup (minProj-bound Q u q) w∈))) (inc (gen v∈))

module _ {P p Q q} (PQ : HullIncl P p Q q) (QP : HullIncl Q q P p) where

  max-hull : ∀ u → maxProj P u p ≡ maxProj Q u q
  max-hull u = Q.≤-antisym (max-incl {P} {p} {Q} {q} PQ u) (max-incl {Q} {q} {P} {p} QP u)

  min-hull : ∀ u → minProj P u p ≡ minProj Q u q
  min-hull u = Q.≤-antisym (min-incl {Q} {q} {P} {p} QP u) (min-incl {P} {p} {Q} {q} PQ u)

  hull-A : ∀ u → A u (edges P) ≡ A u (edges Q)
  hull-A u = trans (sym (projection-width-twice P u p))
    (trans (cong₂ (λ a b → (a - b) + (a - b)) (max-hull u) (min-hull u)) (projection-width-twice Q u q))

  normEdges-hull : normEdges P ≡ normEdges Q
  normEdges-hull = strict-unique (normEdges-upper P) (normEdges-upper Q) (normEdges-strict P) (normEdges-strict Q)
    (λ u → trans (normEdges-A u P) (trans (hull-A u) (sym (normEdges-A u Q))))

  -- Equal vertex hulls give equal perimeters for any homogeneous length.
  per-hull : ∀ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G) (H : Homogeneous G L S) →
    ∀ {p₁ p₂} → Per G L (edges P) p₁ → Per G L (edges Q) p₂ → p₁ ≡ p₂
  per-hull G L S H {p₁} {p₂} r₁ r₂ = per-unique G L
    (subst (λ es → Per G L es p₁) normEdges-hull (normEdges-Per G L S H P r₁))
    (normEdges-Per G L S H Q r₂)

  -- W = ½ ⊙ perimeter (Arithmetic.PolygonWidth) depends only on the vertex hull.
  width-hull : ∀ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G) (D : DistribOverSum G S)
    (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) (H : Homogeneous G L S) →
    width G L S D ℓ isℓ P ≡ width G L S D ℓ isℓ Q
  width-hull G L S D ℓ isℓ H = cong (Width.W G L S D) (per-hull G L S H (perF-Per G L S D ℓ isℓ (edges P)) (perF-Per G L S D ℓ isℓ (edges Q)))
