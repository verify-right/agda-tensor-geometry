{-# OPTIONS --safe --without-K #-}
-- A.10 for one ε in a finite radical tower: perimeter monotonicity discharged.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10 (far-point squeeze):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Arithmetic.A10Trace assumes `PerMono K E`, perimeter monotonicity for all
-- polygons in one K. No K has the lengths of all rational vectors
-- (Arithmetic.FiniteLengthTower), so that hypothesis cannot hold for every
-- polygon. For a given ε only two instances are used:
--
--     PerMonoFor K E P p Q q    Per P ≤ Per Q for two given polygons,
--
-- namely (hull of S, hull of S′) and (hull of S′, hexagon), where
-- S′ = S ∪ {L, R}. `permono-for` proves PerMonoFor from
-- Arithmetic.ClipChain.per-mono in every K that has the lengths of a list
-- `needed` computed from P, Q. The lists of the two instances and the vector
-- (t − ρ, ρ) together lie in one radical tower (Arithmetic.FiniteLengthTower).
--
-- Superseded: `Price.compare` and `Nest.In.a10-ε-in` are false/unused on the active
-- route; use Arithmetic.A6toA10 (ExcessCompare). Regression test:
-- Arithmetic.A10CompareExample.not-compare.
--
-- Results.
--   permono-for      PerMonoFor K E P p Q q from the lengths of `needed`.
--   Nest.a10-ε-in    in a tower T with the lengths of N: W_S ≤ price S + ι ε.
--   Nest.tower       such a tower exists (finite-tower N).
-- The price side is explicit: a price that is monotone under inclusion, the
-- wire law price {L, R} = ι(2t), and the comparison price S′ ≤ price S.
-- Perimeters are those of rational polygons (RatHull) measured in K.
--
-- Open hypotheses.
--   1. The price comparison price (S ∪ {L, R}) ≤ price S. It comes from the
--      cutting trace (Arithmetic.CutStep) and is not derived.
--   2. A concrete RatHull of a finite point set S (a convex polygon with
--      vertices in S whose hull contains S) needs a hull-polygon
--      construction from a list of points (HullPolygon); it is assumed.
--   3. The limit ε → 0 (Arithmetic.A10Trace.a10) needs one K for all ε.
--      The tower here depends on ε: the lengths of (ρ²/ε, ρ) need
--      infinitely many radicands as ε varies. The limit is not discharged.
module Arithmetic.A10Finite where

open import Arithmetic.A10Trace using (farT⁺; farT⁺-gap; farT⁺->)
open import Arithmetic.ClipChain using (per-mono)
open import Arithmetic.ClipPerimeter using (Has)
open import Arithmetic.ClipStep using (Hull)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.FarPointBound as FPB using ()
open import Arithmetic.FarPointHexagon using (hexagon; SW; far-in-hull; L; R)
open import Arithmetic.FarPointHexagonPer using (hexagon-per)
open import Arithmetic.FiniteLengthTower using (FiniteTower; finite-tower)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PolygonPerimeter using (Per; per-unique)
open import Arithmetic.ProjectionChain using (Polygon; Vec; vertices; edges)
open import Arithmetic.RadicalTowerOrder using (Level)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; _∷_; _++_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; ∃; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
  renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _<_ to _<ℚ_; _≤_ to _≤ℚ_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

------------------------------------------------------------------------
-- PerMonoFor and its discharge

PerMonoFor : (K : OrderedDomain) (E : Embedding K) (P : Polygon) (p : Vec) (Q : Polygon) (q : Vec) → Set
PerMonoFor K E P p Q q = ∀ {pP pQ} →
  Per (Lengths.group K E) (Lengths.lengths K E) (edges P) pP →
  Per (Lengths.group K E) (Lengths.lengths K E) (edges Q) pQ →
  OrderedDomain._≤_ K pP pQ

module _ (P : Polygon) (p : Vec) (Q : Polygon) (q : Vec)
         (nc : NonCollinear (vertices p (edges P)))
         (incl : ∀ {z} → z ∈ vertices p (edges P) → Hull Q q z) where

  -- The vectors whose lengths are needed.
  needed : List Point
  needed = proj₁ (per-mono P p Q q nc incl)

  permono-for : ∀ K E → All (Has (Lengths.group K E) (Lengths.lengths K E)) needed → PerMonoFor K E P p Q q
  permono-for K E hs PP PQ = go (proj₂ (per-mono P p Q q nc incl) K E hs)
    where
    open Lengths K E using (group; lengths)
    go : (∃ λ pP → ∃ λ pQ → Per group lengths (edges P) pP × Per group lengths (edges Q) pQ ×
           OrderedDomain._≤_ K pP pQ) → OrderedDomain._≤_ K _ _
    go (pP′ , pQ′ , PP′ , PQ′ , le) =
      subst₂ (OrderedDomain._≤_ K) (per-unique group lengths PP′ PP) (per-unique group lengths PQ′ PQ) le

------------------------------------------------------------------------
-- Rational hulls and their perimeters

-- A convex polygon with vertices among Z whose hull contains Z; rational data.
record RatHull (Z : List Vec) : Set where
  field
    poly : Polygon
    start : Vec
    sites : ∀ {z} → z ∈ vertices start (edges poly) → z ∈ Z
    covers : ∀ {z} → z ∈ Z → Hull poly start z
    noncol : NonCollinear (vertices start (edges poly))

open RatHull public

-- The perimeter of a rational hull in K, and its half W.
record Measured (K : OrderedDomain) (E : Embedding K) {Z : List Vec} (R : RatHull Z) : Set where
  open OrderedDomain K using (Carrier; _+_)
  field
    pp W : Carrier
    per : Per (Lengths.group K E) (Lengths.lengths K E) (edges (poly R)) pp
    half : W + W ≡ pp

InSquare : (cx cy ρ : ℚ) → List Vec → Set
InSquare cx cy ρ S = ∀ {x y} → (x , y) ∈ S →
  (cx -ℚ ρ ≤ℚ x × x ≤ℚ cx +ℚ ρ) × (cy -ℚ ρ ≤ℚ y × y ≤ℚ cy +ℚ ρ)

-- S ∪ {L, R} for the cut t = ρ + ρ²/ε.
far-set : (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (ε : ℚ) (0<ε : 0ℚ <ℚ ε) → List Vec
far-set cx cy ρ 0<ρ S ε 0<ε =
  S ++ L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
     ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []

------------------------------------------------------------------------
-- The bound for one ε

module Nest (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (inbox : InSquare cx cy ρ S)
            (ε : ℚ) (0<ε : 0ℚ <ℚ ε)
            (RS : RatHull S) (RB : RatHull (far-set cx cy ρ 0<ρ S ε 0<ε)) where

  t : ℚ
  t = farT⁺ ρ ε 0<ε

  ρ<t : ρ <ℚ t
  ρ<t = farT⁺-> ρ ε 0<ε 0<ρ

  -- Vertices of the polygon of S lie in the hull of S′; those of S′ in the hexagon.
  incl₁ : ∀ {z} → z ∈ vertices (start RS) (edges (poly RS)) → Hull (poly RB) (start RB) z
  incl₁ m = covers RB (∈-++⁺ˡ (sites RS m))

  incl₂ : ∀ {z} → z ∈ vertices (start RB) (edges (poly RB)) →
    Hull (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) z
  incl₂ m = far-in-hull cx cy ρ t 0<ρ ρ<t S inbox (sites RB m)

  vec : Point
  vec = t -ℚ ρ , ρ

  -- Lengths needed: for the two comparisons, then for (t − ρ, ρ).
  N₁ N₂ : List Point
  N₁ = needed (poly RS) (start RS) (poly RB) (start RB) (noncol RS) incl₁
  N₂ = needed (poly RB) (start RB) (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) (noncol RB) incl₂

  N : List Point
  N = N₁ ++ (N₂ ++ vec ∷ [])

  module In (T : FiniteTower N) where
    private
      K = Level.K (FiniteTower.level T)
      E = Level.embedding (FiniteTower.level T)
      module LK = Lemmas K
    open OrderedDomain K using (Carrier; _≤_; _+_; -_; +-mono-≤)
    open Lemmas K hiding (_<_)
    open Embedding E using (ι)
    open Lengths K E using (IsLenK; group; lengths)

    private
      hs : All (Has group lengths) N
      hs = FiniteTower.lengths T

      hs₁ : All (Has group lengths) N₁
      hs₁ = proj₁ (AllP.++⁻ N₁ {N₂ ++ vec ∷ []} hs)
      hs₂₃ : All (Has group lengths) (N₂ ++ vec ∷ [])
      hs₂₃ = proj₂ (AllP.++⁻ N₁ {N₂ ++ vec ∷ []} hs)
      hs₂ : All (Has group lengths) N₂
      hs₂ = proj₁ (AllP.++⁻ N₂ {vec ∷ []} hs₂₃)
      hs₃ : All (Has group lengths) (vec ∷ [])
      hs₃ = proj₂ (AllP.++⁻ N₂ {vec ∷ []} hs₂₃)

    -- The length of (t − ρ, ρ) in the tower.
    a : Carrier
    a = proj₁ (All.head hs₃)
    la : IsLenK vec a
    la = proj₂ (All.head hs₃)

    private
      double-≤ : ∀ {x y} → x + x ≤ y + y → x ≤ y
      double-≤ {x} {y} h with LK.<-cmp x y
      ... | tri< x<y _ _ = LK.<⇒≤ x<y
      ... | tri≈ _ x≡y _ = ≤-reflexive x≡y
      ... | tri> _ _ y<x = ⊥-elim (LK.<-irrefl refl (LK.<-≤-trans (LK.+-mono-<-≤ y<x (LK.<⇒≤ y<x)) h))

    PM₁ : PerMonoFor K E (poly RS) (start RS) (poly RB) (start RB)
    PM₁ = permono-for (poly RS) (start RS) (poly RB) (start RB) (noncol RS) incl₁ K E hs₁

    PM₂ : PerMonoFor K E (poly RB) (start RB) (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t)
    PM₂ = permono-for (poly RB) (start RB) (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) (noncol RB) incl₂ K E hs₂

    -- Half perimeter is monotone from S to S′.
    W-mono : (A : Measured K E RS) (B : Measured K E RB) → Measured.W A ≤ Measured.W B
    W-mono A B = double-≤ (subst₂ _≤_ (sym (Measured.half A)) (sym (Measured.half B))
      (PM₁ (Measured.per A) (Measured.per B)))

    -- The half perimeter of S′ is at most that of the hexagon.
    width≤hexagon : (B : Measured K E RB) → Measured.W B ≤ ι (ρ +ℚ ρ) + (a + a)
    width≤hexagon B = double-≤
      (subst (_≤ (ι (ρ +ℚ ρ) + (a + a)) + (ι (ρ +ℚ ρ) + (a + a))) (sym (Measured.half B))
        (PM₂ (Measured.per B) (hexagon-per K E ρ t 0<ρ ρ<t la)))

    -- Price side: monotone price, wire law, and the comparison.
    record Price : Set where
      field
        price : List Vec → Carrier
        mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z ≤ price Z′
        wire : price (L cx cy ρ t 0<ρ ρ<t ∷ R cx cy ρ t 0<ρ ρ<t ∷ []) ≡ ι (t +ℚ t)
        compare : price (far-set cx cy ρ 0<ρ S ε 0<ε) ≤ price S

    private module PS = Price

    -- W_S ≤ price S + ι ε.
    a10-ε-in : (P : Price) (A : Measured K E RS) (B : Measured K E RB) →
      Measured.W A ≤ PS.price P S + ι ε
    a10-ε-in P A B = ≤-trans (W-mono A B)
      (≤-trans (≤-reflexive (solve 2 (λ w d → w := ((w :+ (:- d)) :+ d)) refl (Measured.W B) Δ))
        (≤-trans (+-mono-≤ excess (PS.compare P))
          (≤-reflexive (+-comm (ι ε) (PS.price P S)))))
      where
      open S using (solve; _:+_; :-_; _:=_)
      Δ = PS.price P (far-set cx cy ρ 0<ρ S ε 0<ε)
      grows = PS.mono P {L cx cy ρ t 0<ρ ρ<t ∷ R cx cy ρ t 0<ρ ρ<t ∷ []}
        {far-set cx cy ρ 0<ρ S ε 0<ε} (λ { (here refl) → ∈-++⁺ʳ S (here refl)
                                          ; (there (here refl)) → ∈-++⁺ʳ S (there (here refl)) })
      excess : Measured.W B + - Δ ≤ ι ε
      excess = FPB.far-point-excess K E ρ t ε 0<ρ ρ<t (farT⁺-gap ρ ε 0<ε) la
        (width≤hexagon B) (PS.wire P) grows

  -- A tower with the lengths of N exists; `In tower` applies to it.
  tower : FiniteTower N
  tower = finite-tower N
