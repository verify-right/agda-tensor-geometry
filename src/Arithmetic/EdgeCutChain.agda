{-# OPTIONS --safe --without-K #-}
-- The comparison e(S) ≤ e(S′) of Lemma A.10 from cuts along the edge lines of conv S.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10 (proof) and Lemmas A.7(b), A.8, A.9:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Setting. S ⊆ S′ are lists of points of ℚ²; conv is `InHull` (Arithmetic.PlanarHull).
-- The excess e : List Point → V takes values in an ordered abelian group V
-- (e = w − δ, with w = Arithmetic.WidthMask.wMask on masks of sites).
--
-- The proof of A.10 cuts Z₀ = S′ along the line of each edge (p, q) of conv S, in turn,
-- and keeps the side that contains S (the edge half-plane 0 ≤ orient p q). The last
-- set Z_k lies in every edge half-plane of S, hence conv Z_k ⊆ conv S by
-- Arithmetic.PlanarHullEdges.hull⇔edges (A.7(b)) for non-collinear S, and S ⊆ conv Z_k.
--
-- `Ok` is a predicate on lists preserved by the cuts (for example, "all points lie in a
-- fixed finite universe", needed to pass to masks); Ok := λ _ → ⊤ is the unrestricted case.
--
-- Hypotheses (not proved here).
--   EdgeCut S Z p q     the cut of Z along the line of the edge (p, q) of S. It
--                       records
--                         geometry  S ⊆ conv Z⁺ ⊆ conv Z and conv Z⁺ ⊆ {0 ≤ orient p q},
--                         excess    e(Z⁺) + e(Z⁻) ≤ e(Z)   (Lemma A.8; for e = wMask − δ
--                                   Arithmetic.NodeGeomWidth.nodeGeom-of and
--                                   Arithmetic.CutTreeValidG.node-split),
--                                   0 ≤ e(Z⁻)              (Lemma A.9;
--                                   Arithmetic.PointCutNode.e-nonneg-root).
--                       and Ok Z⁺.
--                       Z⁺ = (Z ∩ open side) ++ E, E the two crossings of the line with
--                       conv Z (Arithmetic.PointCutTree); the geometry part needs that
--                       E ⊆ conv Z and that p, q ∈ conv E, as in
--                       Arithmetic.CutDataCrossings. Arithmetic.EdgeCutPoints constructs it
--                       from these facts for lists over a finite universe.
--   HullInvariant e     hull-equal lists have equal excess (wMask-≈ʰ and the hull
--                       invariance of δ, Arithmetic.CutTreeValidG.e-hull).
--
-- Results.
--   cut-keep      e(Z⁺) ≤ e(Z)                          (Lemma A.8 and A.9)
--   sweep         cutting along every edge of a list gives e(Z′) ≤ e(Z) and the
--                 edge half-planes
--   edges-of      the supporting pairs of S, sound and complete
--   edge-trace    e(S) ≤ e(S′)                          (Lemma A.10, comparison step)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Level using () renaming (zero to lzero)
module Arithmetic.EdgeCutChain (G : OrderedAbelianGroup lzero lzero) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHullEdges using (Supports; InEdgeHalfPlanes; hull⇔edges)
open import Data.List.Base using (List; []; _∷_; filter; cartesianProduct)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-cartesianProduct⁺; ∈-cartesianProduct⁻; ∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.All as All using (All; _∷_; all?)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; map′)

open OrderedAbelianGroup G renaming (Carrier to V; _≤_ to _≤ᵛ_)

module _ (e : List Point → V) (Ok : List Point → Set) where

  -- conv A ⊆ conv B.
  _⊑_ : List Point → List Point → Set
  A ⊑ B = ∀ {x} → InHull A x → InHull B x

  -- The cut of Z along the edge line of (p, q) (the open statement).
  record EdgeCut (S Z : List Point) (p q : Point) : Set where
    field
      Z⁺ Z⁻ : List Point
      keeps : S ⊑ Z⁺
      inside : Z⁺ ⊑ Z
      side : ∀ {x} → InHull Z⁺ x → 0ℚ ≤ orient p q x
      split : e Z⁺ + e Z⁻ ≤ᵛ e Z
      nonneg : 0# ≤ᵛ e Z⁻
      ok⁺ : Ok Z⁺

  -- Cutting along every supporting edge of S, starting from any Z ⊒ S.
  EdgeCutter : List Point → Set
  EdgeCutter S = ∀ {Z p q} → Ok Z → p ∈ S → q ∈ S → Supports S p q → S ⊑ Z → EdgeCut S Z p q

  HullInvariant : Set
  HullInvariant = ∀ {A B} → Ok A → Ok B → A ⊑ B → B ⊑ A → e A ≡ e B

  -- Lemmas A.8 and A.9: the kept side does not increase e.
  cut-keep : ∀ {S Z p q} (C : EdgeCut S Z p q) → e (EdgeCut.Z⁺ C) ≤ᵛ e Z
  cut-keep {Z = Z} C = ≤-trans (≤-reflexive (sym (+-identityʳ (e Z⁺))))
    (≤-trans (+-mono-≤ ≤-refl nonneg) split)
    where open EdgeCut C

  Sound : List Point → List (Point × Point) → Set
  Sound S Es = All (λ { (p , q) → p ∈ S × q ∈ S × Supports S p q }) Es

  Complete : List Point → List (Point × Point) → Set
  Complete S Es = ∀ {p q} → p ∈ S → q ∈ S → Supports S p q → (p , q) ∈ Es

  -- Edges of S: the supporting pairs.
  supports? : ∀ S p q → Dec (Supports S p q)
  supports? S p q = map′ (λ a {z} m → All.lookup a m) (λ s → All.tabulate s)
    (all? (λ z → 0ℚ Q.≤? orient p q z) S)

  edges-of : ∀ S → Σ (List (Point × Point)) λ Es → Sound S Es × Complete S Es
  edges-of S = filter (λ { (p , q) → supports? S p q }) (cartesianProduct S S) , sound , complete
    where
    sound : Sound S (filter (λ { (p , q) → supports? S p q }) (cartesianProduct S S))
    sound = All.tabulate (λ {pq} m → let c = ∈-filter⁻ (λ { (p , q) → supports? S p q }) m
      in proj₁ (∈-cartesianProduct⁻ S S (proj₁ c)) , proj₂ (∈-cartesianProduct⁻ S S (proj₁ c)) , proj₂ c)
    complete : Complete S (filter (λ { (p , q) → supports? S p q }) (cartesianProduct S S))
    complete p∈ q∈ s = ∈-filter⁺ (λ { (p , q) → supports? S p q }) (∈-cartesianProduct⁺ p∈ q∈) s

  -- One pass over a list of edges.
  sweep : ∀ {S} → EdgeCutter S → ∀ Es → Sound S Es → ∀ Z → Ok Z → S ⊑ Z →
    Σ (List Point) λ Z′ → Ok Z′ × e Z′ ≤ᵛ e Z × S ⊑ Z′ × Z′ ⊑ Z ×
      (∀ {p q} → (p , q) ∈ Es → ∀ {x} → InHull Z′ x → 0ℚ ≤ orient p q x)
  sweep cutter [] _ Z okZ sz = Z , okZ , ≤-refl , sz , (λ h → h) , (λ ())
  sweep cutter ((p , q) ∷ Es) ((p∈ , q∈ , sup) ∷ sound) Z okZ sz =
    let C = cutter okZ p∈ q∈ sup sz
        Z₁ , ok₁ , le , s₁ , i₁ , sides = sweep cutter Es sound (EdgeCut.Z⁺ C) (EdgeCut.ok⁺ C) (EdgeCut.keeps C)
    in Z₁ , ok₁ , ≤-trans le (cut-keep C) , s₁ , (λ h → EdgeCut.inside C (i₁ h))
      , (λ { (here refl) → λ h → EdgeCut.side C (i₁ h) ; (there m) → sides m })

  -- Lemma A.10, comparison step: S ⊆ conv S′ and a cutter along the edges of S give
  -- e(S) ≤ e(S′).
  edge-trace : ∀ {S S′} → NonCollinear S → EdgeCutter S → HullInvariant → Ok S → Ok S′ →
    S ⊑ S′ → e S ≤ᵛ e S′
  edge-trace {S} {S′} nc cutter inv okS okS′ sS =
    let Es , sound , complete = edges-of S
        Z′ , okZ , le , sZ , iZ , sides = sweep cutter Es sound S′ okS′ sS
        back : Z′ ⊑ S
        back {x} h = proj₂ (hull⇔edges nc)
          (λ {p} {q} p∈ q∈ sup → sides (complete {p} {q} p∈ q∈ (λ {z} m → sup {z} m)) h)
    in subst (_≤ᵛ e S′) (inv okZ okS back sZ) le
