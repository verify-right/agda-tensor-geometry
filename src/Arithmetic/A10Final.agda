{-# OPTIONS --safe --without-K #-}
-- A.10 in Rad: the measured hull in the finite tower K_ε is derived.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Arithmetic.A10Limit.Limit.Hyp′ takes `measK`, the half perimeter of the hull
-- of S′ = S ∪ {L, R} in the finite tower K_ε. It is derivable: the length list
-- N of Arithmetic.A10Finite.Nest ends in the edges of the polygon of S′
-- (the suffix of N₂ = needed(poly RB, hexagon) added by Arithmetic.ClipChain.per-mono),
-- so K_ε has the length of every edge, and `per-mono` gives the perimeter
-- Per of that polygon.
--
-- `measured-of`  in any ordered domain with an Embedding, a perimeter of the
--                edges of a rational hull gives `Measured` (W = ι(1/2)·perimeter).
-- `measK-derived` the hypothesis `measK` of A10Rad.Hyp holds for every RatHull.
module Arithmetic.A10Final where

open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set; module Nest; poly; needed)
open import Arithmetic.ClipStep using (Hull)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Polygon; vertices)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (∃; _×_)
open import Arithmetic.A10Limit using (module Limit)
open import Arithmetic.ClipChain using (per-mono)
open import Arithmetic.ClipPerimeter using (Has)
open import Arithmetic.FarPointHexagon using (hexagon; SW)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.FiniteLengthTower using (FiniteTower)
open import Arithmetic.NoInfinitesimals using (half; half+half)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; edges)
open import Arithmetic.RadicalTowerOrder using (Level)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.List.Base using (List; _∷_; [] ; _++_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_<_ to _<ℚ_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

-- A perimeter gives the half perimeter.
module _ (K : OrderedDomain) (E : Embedding K) where
  private
    module KD = OrderedDomain K
    open Embedding E using (ι; ι-+; ι-1)
    open Lengths K E using (group; lengths)

  measured-of : ∀ {Z} (R : RatHull Z) {p} → Per group lengths (edges (poly R)) p → Measured K E R
  measured-of R {p} per = record
    { pp = p ; W = ι (half 1ℚ) KD.* p ; per = per
    ; half = trans (sym (IsCommutativeRing.distribʳ KD.isCommutativeRing p (ι (half 1ℚ)) (ι (half 1ℚ))))
        (trans (cong (λ z → z KD.* p) (trans (sym (ι-+ (half 1ℚ) (half 1ℚ))) (trans (cong ι (half+half 1ℚ)) ι-1)))
          (IsCommutativeRing.*-identityˡ KD.isCommutativeRing p)) }

-- The middle block of a list of the shape N₁ ++ (N₂ ++ v ∷ []).
middle : ∀ {A : Set} {Q : A → Set} (N₁ N₂ : List A) {v} → All Q (N₁ ++ (N₂ ++ v ∷ [])) → All Q N₂
middle N₁ N₂ {v} h = proj₁ (AllP.++⁻ N₂ {v ∷ []} (proj₂ (AllP.++⁻ N₁ h)))

-- The perimeter of the first polygon of `permono-for` exists in every K with the lengths of `needed`.
per-needed : (P : Polygon) (p : Vec) (Q : Polygon) (q : Vec)
  (nc : NonCollinear (vertices p (edges P))) (incl : ∀ {z} → z ∈ vertices p (edges P) → Hull Q q z)
  (K : OrderedDomain) (E : Embedding K) →
  All (Has (Lengths.group K E) (Lengths.lengths K E)) (needed P p Q q nc incl) →
  ∃ λ pP → Per (Lengths.group K E) (Lengths.lengths K E) (edges P) pP
per-needed P p Q q nc incl K E hs = go (proj₂ (per-mono P p Q q nc incl) K E hs)
  where
  go : (∃ λ pP → ∃ λ pQ → Per (Lengths.group K E) (Lengths.lengths K E) (edges P) pP
        × Per (Lengths.group K E) (Lengths.lengths K E) (edges Q) pQ
        × OrderedDomain._≤_ K pP pQ) → ∃ λ pP → Per (Lengths.group K E) (Lengths.lengths K E) (edges P) pP
  go (pP , _ , PP , _) = pP , PP

-- A tower with the lengths of N₁ ++ (needed ++ v ∷ []) measures the hull R. Stated for any containing polygon Q and
-- any list N₁, so that the list of `Nest` is not evaluated.
measured-in : ∀ {Z} (R : RatHull Z) (Q : Polygon) (q : Vec)
  (incl : ∀ {z} → z ∈ vertices (RatHull.start R) (edges (poly R)) → Hull Q q z)
  (N₁ : List Vec) (v : Vec)
  (T : FiniteTower (N₁ ++ (needed (poly R) (RatHull.start R) Q q (RatHull.noncol R) incl ++ v ∷ []))) →
  Measured (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) R
measured-in R Q q incl N₁ v T =
  measured-of K E R (proj₂ (per-needed (poly R) (RatHull.start R) Q q (RatHull.noncol R) incl K E
    (middle N₁ (needed (poly R) (RatHull.start R) Q q (RatHull.noncol R) incl) (FiniteTower.lengths T))))
  where
  K = Level.K (FiniteTower.level T)
  E = Level.embedding (FiniteTower.level T)

-- The finite tower for ε measures the hull of S′.
measured-tower : ∀ (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (inbox : InSquare cx cy ρ S)
  (ε : ℚ) (0<ε : 0ℚ <ℚ ε) (RS : RatHull S) (RB : RatHull (far-set cx cy ρ 0<ρ S ε 0<ε))
  (T : FiniteTower (Nest.N cx cy ρ 0<ρ S inbox ε 0<ε RS RB)) →
  Measured (Level.K (FiniteTower.level T)) (Level.embedding (FiniteTower.level T)) RB
measured-tower cx cy ρ 0<ρ S inbox ε 0<ε RS RB T =
  measured-in RB (hexagon ρ X.t 0<ρ X.ρ<t) (SW cx cy ρ X.t 0<ρ X.ρ<t) X.incl₂ X.N₁ X.vec T
  where module X = Nest cx cy ρ 0<ρ S inbox ε 0<ε RS RB
