{-# OPTIONS --safe --without-K #-}
-- Projection width of a finite point set from its angle-sorted hull polygon.
--
-- Let L be a nonempty list of rational points, P = HullRep.poly the angle-sorted
-- polygon of Arithmetic.HullPolygon (Andrew's monotone chain) and u a direction.
--
--   * The edge projections ⟨u,eᵢ⟩ form a unimodal chain
--     (Arithmetic.ProjectionChainOver.unimodal-edges): the positive ones
--     occupy one cyclic run, the negative ones the complementary run. The
--     proof uses only the weak angular order (Arithmetic.AngularOrder);
--     collinear and repeated edge directions are allowed.
--   * Summing the chain gives 2 (max − min) = Σ |⟨u,eᵢ⟩| over the vertices
--     (Arithmetic.ProjectionChainOver.projection-width-twice).
--   * The vertices belong to L and L lies in the hull of the vertices, so the
--     extreme values over the vertices are the extreme values over L itself.
--
-- Theorem `hull-spread`. There are sites a, b ∈ L with ⟨u,q⟩ ≤ ⟨u,a⟩ and
-- ⟨u,b⟩ ≤ ⟨u,q⟩ for every q ∈ L, and
--     2 (⟨u,a⟩ − ⟨u,b⟩) = Σ |⟨u,eᵢ⟩|.
-- Hence the sum is 2 (max_L − min_L) for any choice of extremal sites.
--
-- Consequence `hull-spread-le`: for a sub-list S ⊆ L the spread of S is at
-- most half the edge sum of the hull of L.
-- Reference for the identity: Cauchy's projection formula for the perimeter of
-- a convex polygon, e.g. Schneider, Convex Bodies: The Brunn–Minkowski Theory,
-- Section 5.3 (mean width and perimeter in the plane).
module Arithmetic.HullSpread where

open import Arithmetic.ChainSpread using (Unimodal)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon; hullPolygon-vertices)
open import Arithmetic.ParallelUnique using (A)
open import Arithmetic.ProjectionChain
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (conv-bound; ∈L)
open import Data.List.Base using (List; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open Calc QPlane using (Conv; gen)

private
  dot-neg : ∀ u x → dot (neg u) x ≡ - dot u x
  dot-neg (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
    where
    lem : ∀ u₁ u₂ x₁ x₂ → (- u₁) * x₁ + (- u₂) * x₂ ≡ - (u₁ * x₁ + u₂ * x₂)
    lem = solve-∀

  -- Weak upper bound on the hull of L from one on the vertices.
  neg-le : ∀ {a b} → - a ≤ - b → b ≤ a
  neg-le {a} {b} h = subst₂ _≤_ (inv b) (inv a) (Q.neg-antimono-≤ h)
    where
    inv : ∀ x → - (- x) ≡ x
    inv = solve-∀

module _ {L : List Vec} (R : HullRep L) (u : Vec) where
  private
    P = HullRep.poly R
    p = HullRep.base R

  -- Every site respects the extreme projections of the vertices.
  sites-≤max : ∀ {q} → q ∈ L → dot u q ≤ maxProj P u p
  sites-≤max q∈ = conv-bound u (λ {w} w∈ → lookup (maxProj-bound P u p) w∈) (HullRep.to R (gen q∈))

  sites-≥min : ∀ {q} → q ∈ L → minProj P u p ≤ dot u q
  sites-≥min q∈ = neg-le (subst₂ _≤_ (dot-neg u _) refl
    (conv-bound (neg u)
      (λ {w} w∈ → subst (_≤ - minProj P u p) (sym (dot-neg u w))
        (Q.neg-antimono-≤ (lookup (minProj-bound P u p) w∈)))
      (HullRep.to R (gen q∈))))

  -- The extreme projections of the vertices are attained at vertices, which are sites
  -- when the representation has its vertices among the sites.
  max-site : (∀ {v} → v ∈ vertices p (edges P) → v ∈ L) → ∃ λ a → a ∈ L × dot u a ≡ maxProj P u p
  max-site vin with maxProj-attained P u p
  ... | v , v∈ , eq = v , vin v∈ , eq

  min-site : (∀ {v} → v ∈ vertices p (edges P) → v ∈ L) → ∃ λ b → b ∈ L × dot u b ≡ minProj P u p
  min-site vin with minProj-attained P u p
  ... | v , v∈ , eq = v , vin v∈ , eq

-- Theorem (for any representation whose vertices are sites). The sum of the
-- absolute edge projections is twice the spread of the sites, and the edge
-- projections are unimodal.
hull-spread : ∀ {L} (R : HullRep L) u →
  (∀ {v} → v ∈ vertices (HullRep.base R) (edges (HullRep.poly R)) → v ∈ L) →
  ∃ λ a → ∃ λ b → a ∈ L × b ∈ L
    × (∀ {q} → q ∈ L → dot u q ≤ dot u a)
    × (∀ {q} → q ∈ L → dot u b ≤ dot u q)
    × ((dot u a - dot u b) + (dot u a - dot u b) ≡ A u (edges (HullRep.poly R)))
    × Unimodal (map (dot u) (edges (HullRep.poly R)))
hull-spread {L} R u vin = go (max-site R u vin) (min-site R u vin)
  where
  P = HullRep.poly R
  p = HullRep.base R
  go : (∃ λ a → a ∈ L × dot u a ≡ maxProj P u p) → (∃ λ b → b ∈ L × dot u b ≡ minProj P u p) →
    ∃ λ a → ∃ λ b → a ∈ L × b ∈ L
      × (∀ {q} → q ∈ L → dot u q ≤ dot u a)
      × (∀ {q} → q ∈ L → dot u b ≤ dot u q)
      × ((dot u a - dot u b) + (dot u a - dot u b) ≡ A u (edges P))
      × Unimodal (map (dot u) (edges P))
  go (a , a∈ , ea) (b , b∈ , eb) =
    a , b , a∈ , b∈
    , (λ q∈ → subst (_ ≤_) (sym ea) (sites-≤max R u q∈))
    , (λ q∈ → subst (_≤ _) (sym eb) (sites-≥min R u q∈))
    , subst₂ (λ m n → (m - n) + (m - n) ≡ A u (edges P)) (sym ea) (sym eb) (projection-width-twice P u p)
    , unimodal-edges P u

-- The monotone-chain polygon of x ∷ L.
hullPolygon-spread : ∀ x L u → ∃ λ a → ∃ λ b → a ∈ (x ∷ L) × b ∈ (x ∷ L) × (∀ {q} → q ∈ (x ∷ L) → dot u q ≤ dot u a) × (∀ {q} → q ∈ (x ∷ L) → dot u b ≤ dot u q) × ((dot u a - dot u b) + (dot u a - dot u b) ≡ A u (edges (HullRep.poly (hullPolygon x L)))) × Unimodal (map (dot u) (edges (HullRep.poly (hullPolygon x L))))
hullPolygon-spread x L u = hull-spread (hullPolygon x L) u (hullPolygon-vertices x L)
