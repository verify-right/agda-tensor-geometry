{-# OPTIONS --safe --without-K #-}
-- Edge projections of an angle-sorted rational polygon form a unimodal chain.
--
-- Vectors are pairs of rationals. A polygon is a list of edge vectors
-- eᵢ ∈ ℚ² of sum zero, sorted by angle in a counterclockwise turn:
--
--   * `up` lists edges in the half-open upper half-plane
--       Upper e  :  0 < e₂  or  (e₂ = 0 and 0 < e₁)
--     in weakly increasing angle, meaning cross x y ≥ 0 for every x before y;
--   * `lo` lists edges e with −e Upper, sorted the same way.
--
-- No normalization and no angle function enter: only products and signs.
-- Collinear and repeated directions are allowed, so a point (no edges), a
-- segment (e, −e) and degenerate triangles are polygons.
--
-- Cone lemma (`descent`, `ascent`). Let x, y be Upper with cross x y ≥ 0.
-- If ⟨u,x⟩ > 0 > ⟨u,y⟩ then u₁ > 0, and if ⟨u,x⟩ < 0 < ⟨u,y⟩ then u₁ < 0.
-- Proof: the Cramer identity cross x y · u₁ = ⟨u,x⟩ y₂ − ⟨u,y⟩ x₂ gives
-- cross x y · u₁ ≥ 0 when ⟨u,x⟩ > 0 > ⟨u,y⟩, since x₂, y₂ ≥ 0. If u₁ ≤ 0 then
-- both terms vanish, so x₂ = 0, hence x₁ > 0 and ⟨u,x⟩ = u₁x₁ ≤ 0, a
-- contradiction.
--
-- Theorem `unimodal-edges`. For every u the list ⟨u,eᵢ⟩ over up ++ lo is
-- Unimodal (Arithmetic.ChainSpread). In the half `up`, pairs x before y
-- with ⟨u,x⟩ < 0 < ⟨u,y⟩ force u₁ < 0 and pairs with ⟨u,x⟩ > 0 > ⟨u,y⟩ force
-- u₁ > 0; in `lo` the roles swap because −e is Upper. So for u₁ ≥ 0 the half
-- `up` has no negative before positive and `lo` has no positive before
-- negative (Arithmetic.SignSplit), giving blocks + − − +; for u₁ ≤ 0 the
-- blocks are − + + −.
module Arithmetic.ProjectionChain where

open import Arithmetic.ChainSpread
open import Arithmetic.SignSplit
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-assoc; map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺; map⁻)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; nonNegative; nonPositive; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

Vec : Set
Vec = ℚ × ℚ

dot cross : Vec → Vec → ℚ
dot   (u₁ , u₂) (e₁ , e₂) = u₁ * e₁ + u₂ * e₂
cross (x₁ , x₂) (y₁ , y₂) = x₁ * y₂ - x₂ * y₁

neg : Vec → Vec
neg (e₁ , e₂) = - e₁ , - e₂

Upper : Vec → Set
Upper (e₁ , e₂) = 0ℚ < e₂ ⊎ (e₂ ≡ 0ℚ × 0ℚ < e₁)

------------------------------------------------------------------------
-- Sign helpers

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  np* : ∀ {a b} → 0ℚ ≤ a → b ≤ 0ℚ → a * b ≤ 0ℚ
  np* {a} {b} ha hb = Q.nonPositive⁻¹ (a * b) {{Q.nonNeg*nonPos⇒nonPos a {{nonNegative ha}} b {{nonPositive hb}}}}

  pp* : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  pp* {a} {b} ha hb = Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive ha}} b {{positive hb}}}}

  0≤upper₂ : ∀ {x₁ x₂} → Upper (x₁ , x₂) → 0ℚ ≤ x₂
  0≤upper₂ (inj₁ h)         = Q.<⇒≤ h
  0≤upper₂ (inj₂ (refl , _)) = Q.≤-refl

  cramer : ∀ u₁ u₂ x₁ x₂ y₁ y₂ →
    (x₁ * y₂ - x₂ * y₁) * u₁ ≡ (u₁ * x₁ + u₂ * x₂) * y₂ + (- (u₁ * y₁ + u₂ * y₂)) * x₂
  cramer = solve-∀

  dot-neg : ∀ u₁ u₂ x₁ x₂ → (- u₁) * x₁ + (- u₂) * x₂ ≡ - (u₁ * x₁ + u₂ * x₂)
  dot-neg = solve-∀

  dot-zero₂ : ∀ u₁ u₂ x₁ → u₁ * x₁ + u₂ * 0ℚ ≡ u₁ * x₁
  dot-zero₂ = solve-∀

------------------------------------------------------------------------
-- Cone lemma

-- Positive entry first, negative second: u₁ > 0.
descent : ∀ u x y → Upper x → Upper y → 0ℚ ≤ cross x y →
  0ℚ < dot u x → dot u y < 0ℚ → 0ℚ < proj₁ u
descent (u₁ , u₂) (x₁ , x₂) (y₁ , y₂) ux uy c gx gy with 0ℚ Q.<? u₁
... | yes 0<u₁ = 0<u₁
... | no ¬0<u₁ = contradiction-case (Q.≮⇒≥ ¬0<u₁)
  where
  g = dot (u₁ , u₂) (x₁ , x₂)
  h = dot (u₁ , u₂) (y₁ , y₂)
  t₁ t₂ : ℚ
  t₁ = g * y₂
  t₂ = (- h) * x₂

  ident : (x₁ * y₂ - x₂ * y₁) * u₁ ≡ t₁ + t₂
  ident = cramer u₁ u₂ x₁ x₂ y₁ y₂

  0≤t₁ : 0ℚ ≤ t₁
  0≤t₁ = nn* (Q.<⇒≤ gx) (0≤upper₂ uy)

  0<-h : 0ℚ < - h
  0<-h = Q.neg-antimono-< gy

  sum≤0 : u₁ ≤ 0ℚ → t₁ + t₂ ≤ 0ℚ
  sum≤0 u₁≤0 = Q.≤-trans (Q.≤-reflexive (sym ident)) (np* c u₁≤0)

  contradiction-case : u₁ ≤ 0ℚ → 0ℚ < u₁
  contradiction-case u₁≤0 = by-upper ux u₁≤0
    where
    by-upper : Upper (x₁ , x₂) → u₁ ≤ 0ℚ → 0ℚ < u₁
    by-upper ux u₁≤0 with ux
    ... | inj₁ 0<x₂ =
      contradiction
        (Q.<-≤-trans (pp* 0<-h 0<x₂)
          (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ t₂))) (Q.+-monoˡ-≤ t₂ 0≤t₁)))
        (Q.≤⇒≯ (sum≤0 u₁≤0))
    ... | inj₂ (refl , 0<x₁) =
      contradiction gx
        (Q.≤⇒≯ (Q.≤-trans (Q.≤-reflexive (dot-zero₂ u₁ u₂ x₁))
                  (Q.≤-trans (Q.≤-reflexive (Q.*-comm u₁ x₁)) (np* (Q.<⇒≤ 0<x₁) u₁≤0))))

private
  neg-pos⇒neg : ∀ a → 0ℚ < - a → a < 0ℚ
  neg-pos⇒neg a 0<-a with Q.<-cmp a 0ℚ
  ... | tri< a<0 _ _ = a<0
  ... | tri≈ _ eq _  = contradiction (subst (0ℚ <_) (cong -_ eq) 0<-a) (Q.<-irrefl refl)
  ... | tri> _ _ 0<a = contradiction (Q.neg-antimono-< 0<a) (Q.<-asym 0<-a)

-- Negative entry first, positive second: u₁ < 0.
ascent : ∀ u x y → Upper x → Upper y → 0ℚ ≤ cross x y →
  dot u x < 0ℚ → 0ℚ < dot u y → proj₁ u < 0ℚ
ascent (u₁ , u₂) x@(x₁ , x₂) y@(y₁ , y₂) ux uy c gx gy =
  neg-pos⇒neg u₁ (descent (- u₁ , - u₂) x y ux uy c
    (subst (0ℚ <_) (sym (dot-neg u₁ u₂ x₁ x₂)) (Q.neg-antimono-< gx))
    (subst (_< 0ℚ) (sym (dot-neg u₁ u₂ y₁ y₂)) (Q.neg-antimono-< gy)))

------------------------------------------------------------------------
-- Polygons

Sorted : Vec → Vec → Set
Sorted x y = 0ℚ ≤ cross x y

vecSum : List Vec → Vec
vecSum []             = 0ℚ , 0ℚ
vecSum ((a , b) ∷ es) = let (c , d) = vecSum es in a + c , b + d

-- Edges of a convex polygon, split into the two half-planes. A point has
-- no edges, a segment has the edges e and −e.
record Polygon : Set where
  field
    up        : List Vec
    lo        : List Vec
    up-upper  : All Upper up
    up-sorted : AllPairs Sorted up
    lo-upper  : All (λ e → Upper (neg e)) lo
    lo-sorted : AllPairs Sorted lo
    closed    : vecSum (up ++ lo) ≡ (0ℚ , 0ℚ)

  edges : List Vec
  edges = up ++ lo

open Polygon public

private
  cross-neg : ∀ x y → cross (neg x) (neg y) ≡ cross x y
  cross-neg (x₁ , x₂) (y₁ , y₂) = lem x₁ x₂ y₁ y₂
    where
    lem : ∀ x₁ x₂ y₁ y₂ → (- x₁) * (- y₂) - (- x₂) * (- y₁) ≡ x₁ * y₂ - x₂ * y₁
    lem = solve-∀

  dot-neg′ : ∀ u e → dot u (neg e) ≡ - dot u e
  dot-neg′ (u₁ , u₂) (e₁ , e₂) = lem u₁ u₂ e₁ e₂
    where
    lem : ∀ u₁ u₂ e₁ e₂ → u₁ * (- e₁) + u₂ * (- e₂) ≡ - (u₁ * e₁ + u₂ * e₂)
    lem = solve-∀

  -- A pair condition on projections, derived from a condition on every
  -- sorted pair, lifts to AllPairs over the mapped list.
  module _ {U : Vec → Set} {R : ℚ → ℚ → Set} (g : Vec → ℚ)
           (step : ∀ {x y} → U x → U y → Sorted x y → R (g x) (g y)) where

    row : ∀ {x E} → U x → All U E → All (Sorted x) E → All (R (g x)) (map g E)
    row ux []         []         = []
    row ux (uy ∷ uE) (sy ∷ sE) = step ux uy sy ∷ row ux uE sE

    pairs : ∀ {E} → All U E → AllPairs Sorted E → AllPairs R (map g E)
    pairs []         []         = []
    pairs (ux ∷ uE) (sx ∷ sE) = row ux uE sx ∷ pairs uE sE

-- Half-plane lemmas: which pairs of projections may occur.
module _ (u : Vec) where
  private
    u₁ = proj₁ u

  up-noRise : ¬ (u₁ < 0ℚ) → ∀ {E} → All Upper E → AllPairs Sorted E → AllPairs NoRise (map (dot u) E)
  up-noRise n = pairs (dot u) (λ ux uy s (gx , gy) → n (ascent u _ _ ux uy s gx gy))

  up-noFall : ¬ (0ℚ < u₁) → ∀ {E} → All Upper E → AllPairs Sorted E → AllPairs NoFall (map (dot u) E)
  up-noFall n = pairs (dot u) (λ ux uy s (gx , gy) → n (descent u _ _ ux uy s gx gy))

  lo-noFall : ¬ (u₁ < 0ℚ) → ∀ {E} → All (λ e → Upper (neg e)) E → AllPairs Sorted E → AllPairs NoFall (map (dot u) E)
  lo-noFall n = pairs (dot u) (λ {x} {y} ux uy s (gx , gy) →
    n (ascent u (neg x) (neg y) ux uy (subst (0ℚ ≤_) (sym (cross-neg x y)) s)
         (subst (_< 0ℚ) (sym (dot-neg′ u x)) (Q.neg-antimono-< gx))
         (subst (0ℚ <_) (sym (dot-neg′ u y)) (Q.neg-antimono-< gy))))

  lo-noRise : ¬ (0ℚ < u₁) → ∀ {E} → All (λ e → Upper (neg e)) E → AllPairs Sorted E → AllPairs NoRise (map (dot u) E)
  lo-noRise n = pairs (dot u) (λ {x} {y} ux uy s (gx , gy) →
    n (descent u (neg x) (neg y) ux uy (subst (0ℚ ≤_) (sym (cross-neg x y)) s)
         (subst (0ℚ <_) (sym (dot-neg′ u x)) (Q.neg-antimono-< gx))
         (subst (_< 0ℚ) (sym (dot-neg′ u y)) (Q.neg-antimono-< gy))))

------------------------------------------------------------------------
-- Unimodality of the edge projections

private
  rearr : ∀ {A : Set} (a b c d : List A) → (a ++ b) ++ (c ++ d) ≡ a ++ (b ++ c) ++ d
  rearr a b c d = trans (++-assoc a b (c ++ d)) (cong (a ++_) (sym (++-assoc b c d)))

  assemble⁺ : ∀ {a b} → Split⁺⁻ a → Split⁻⁺ b → Unimodal (a ++ b)
  assemble⁺ (A₁ , B₁ , e₁ , hA₁ , hB₁) (A₂ , B₂ , e₂ , hA₂ , hB₂) =
    subst Unimodal (sym (trans (cong₂ _++_ e₁ e₂) (rearr A₁ B₁ A₂ B₂)))
      (pnp hA₁ (++⁺ hB₁ hA₂) hB₂)

  assemble⁻ : ∀ {a b} → Split⁻⁺ a → Split⁺⁻ b → Unimodal (a ++ b)
  assemble⁻ (A₁ , B₁ , e₁ , hA₁ , hB₁) (A₂ , B₂ , e₂ , hA₂ , hB₂) =
    subst Unimodal (sym (trans (cong₂ _++_ e₁ e₂) (rearr A₁ B₁ A₂ B₂)))
      (npn hA₁ (++⁺ hB₁ hA₂) hB₂)

-- Theorem. For every direction u the projections of the edges of a
-- polygon form a unimodal chain.
unimodal-edges : (P : Polygon) (u : Vec) → Unimodal (map (dot u) (edges P))
unimodal-edges P u with 0ℚ Q.≤? proj₁ u
... | yes 0≤u₁ =
  subst Unimodal (sym (map-++ (dot u) (up P) (lo P)))
    (assemble⁺
      (split-noRise (up-noRise u (Q.≤⇒≯ 0≤u₁) (up-upper P) (up-sorted P)))
      (split-noFall (lo-noFall u (Q.≤⇒≯ 0≤u₁) (lo-upper P) (lo-sorted P))))
... | no ¬0≤u₁ =
  subst Unimodal (sym (map-++ (dot u) (up P) (lo P)))
    (assemble⁻
      (split-noFall (up-noFall u (Q.<-asym (Q.≰⇒> ¬0≤u₁)) (up-upper P) (up-sorted P)))
      (split-noRise (lo-noRise u (Q.<-asym (Q.≰⇒> ¬0≤u₁)) (lo-upper P) (lo-sorted P))))

------------------------------------------------------------------------
-- The projection identity

-- Vertices p, p + e₀, p + e₀ + e₁, … of the polygon walk from p.
vertices : Vec → List Vec → List Vec
vertices p []             = p ∷ []
vertices p (e@(e₁ , e₂) ∷ es) = p ∷ vertices (proj₁ p + e₁ , proj₂ p + e₂) es

private
  dot-add : ∀ u p e → dot u (proj₁ p + proj₁ e , proj₂ p + proj₂ e) ≡ dot u p + dot u e
  dot-add (u₁ , u₂) (p₁ , p₂) (e₁ , e₂) = lem u₁ u₂ p₁ p₂ e₁ e₂
    where
    lem : ∀ u₁ u₂ p₁ p₂ e₁ e₂ →
      u₁ * (p₁ + e₁) + u₂ * (p₂ + e₂) ≡ (u₁ * p₁ + u₂ * p₂) + (u₁ * e₁ + u₂ * e₂)
    lem = solve-∀

  dot-vertices : ∀ u p es → map (dot u) (vertices p es) ≡ chain (dot u p) (map (dot u) es)
  dot-vertices u p []        = refl
  dot-vertices u p (e ∷ es)  =
    cong₂ _∷_ refl (trans (dot-vertices u _ es) (cong (λ s → chain s (map (dot u) es)) (dot-add u p e)))

  dot-sum : ∀ u es → sumℚ (map (dot u) es) ≡ dot u (vecSum es)
  dot-sum u []              = sym (lem (proj₁ u) (proj₂ u))
    where
    lem : ∀ u₁ u₂ → u₁ * 0ℚ + u₂ * 0ℚ ≡ 0ℚ
    lem = solve-∀
  dot-sum u ((e₁ , e₂) ∷ es) = trans (cong (dot u (e₁ , e₂) +_) (dot-sum u es)) (sym (lem (proj₁ u) (proj₂ u) e₁ e₂ (vecSum es)))
    where
    lem : ∀ u₁ u₂ e₁ e₂ v → u₁ * (e₁ + proj₁ v) + u₂ * (e₂ + proj₂ v)
                              ≡ (u₁ * e₁ + u₂ * e₂) + (u₁ * proj₁ v + u₂ * proj₂ v)
    lem u₁ u₂ e₁ e₂ (v₁ , v₂) = lem′ u₁ u₂ e₁ e₂ v₁ v₂
      where
      lem′ : ∀ u₁ u₂ e₁ e₂ v₁ v₂ → u₁ * (e₁ + v₁) + u₂ * (e₂ + v₂)
                                  ≡ (u₁ * e₁ + u₂ * e₂) + (u₁ * v₁ + u₂ * v₂)
      lem′ = solve-∀

  closed-sum : ∀ (P : Polygon) u → sumℚ (map (dot u) (edges P)) ≡ 0ℚ
  closed-sum P u = trans (dot-sum u (edges P)) (trans (cong (dot u) (closed P)) (lem (proj₁ u) (proj₂ u)))
    where
    lem : ∀ u₁ u₂ → u₁ * 0ℚ + u₂ * 0ℚ ≡ 0ℚ
    lem = solve-∀

-- Largest and smallest value of ⟨u,·⟩ over the vertices of the walk from p.
maxProj minProj : Polygon → Vec → Vec → ℚ
maxProj P u p = vmax (dot u p) (map (dot u) (edges P))
minProj P u p = vmin (dot u p) (map (dot u) (edges P))

-- The extreme values are attained at, and bound, every vertex.
maxProj-bound : ∀ P u p → All (λ q → dot u q ≤ maxProj P u p) (vertices p (edges P))
maxProj-bound P u p =
  map⁻ (subst (All (_≤ maxProj P u p)) (sym (dot-vertices u p (edges P))) (vmax-ub (dot u p) (map (dot u) (edges P))))

minProj-bound : ∀ P u p → All (λ q → minProj P u p ≤ dot u q) (vertices p (edges P))
minProj-bound P u p =
  map⁻ (subst (All (minProj P u p ≤_)) (sym (dot-vertices u p (edges P))) (vmin-lb (dot u p) (map (dot u) (edges P))))

-- Theorem (projection identity). The projected width of the polygon, the
-- spread of ⟨u,·⟩ over its vertices, is half the sum of the absolute edge
-- projections:
--   2 (max ⟨u,q⟩ − min ⟨u,q⟩) = Σ |⟨u,eᵢ⟩|.
projection-width-twice : ∀ P u p →
  (maxProj P u p - minProj P u p) + (maxProj P u p - minProj P u p)
    ≡ absSum (map (dot u) (edges P))
projection-width-twice P u p = spread-twice (unimodal-edges P u) (closed-sum P u) (dot u p)

maxProj-attained : ∀ P u p → ∃ λ q → q ∈ vertices p (edges P) × dot u q ≡ maxProj P u p
maxProj-attained P u p with ∈-map⁻ (dot u) (subst (maxProj P u p ∈_) (sym (dot-vertices u p (edges P))) (vmax-mem (dot u p) (map (dot u) (edges P))))
... | q , q∈ , eq = q , q∈ , sym eq

minProj-attained : ∀ P u p → ∃ λ q → q ∈ vertices p (edges P) × dot u q ≡ minProj P u p
minProj-attained P u p with ∈-map⁻ (dot u) (subst (minProj P u p ∈_) (sym (dot-vertices u p (edges P))) (vmin-mem (dot u p) (map (dot u) (edges P))))
... | q , q∈ , eq = q , q∈ , sym eq

------------------------------------------------------------------------
-- Segments

private
  double-inj : ∀ {a b} → a + a ≡ b + b → a ≡ b
  double-inj {a} {b} eq with Q.<-cmp a b
  ... | tri≈ _ ab _ = ab
  ... | tri< a<b _ _ = contradiction eq (Q.<⇒≢ (Q.+-mono-< a<b a<b))
  ... | tri> _ _ b<a = contradiction (sym eq) (Q.<⇒≢ (Q.+-mono-< b<a b<a))

  neg-neg : ∀ p → - (- p) ≡ p
  neg-neg = solve-∀

  neg-neg-vec : ∀ e → neg (neg e) ≡ e
  neg-neg-vec (e₁ , e₂) = cong₂ _,_ (neg-neg e₁) (neg-neg e₂)

  zero-sum : ∀ a → a + (- a + 0ℚ) ≡ 0ℚ
  zero-sum = solve-∀

-- The segment from p to p + e traversed forth and back: edges e and −e.
segment : (e : Vec) → Upper e → Polygon
segment e ue = record
  { up        = e ∷ []
  ; lo        = neg e ∷ []
  ; up-upper  = ue ∷ []
  ; up-sorted = [] ∷ []
  ; lo-upper  = subst Upper (sym (neg-neg-vec e)) ue ∷ []
  ; lo-sorted = [] ∷ []
  ; closed    = cong₂ _,_ (zero-sum (proj₁ e)) (zero-sum (proj₂ e))
  }

-- Corollary (segment calibration). The projected width of a segment is the
-- absolute projection of its direction.
segment-width : ∀ e ue u p →
  maxProj (segment e ue) u p - minProj (segment e ue) u p ≡ ∣ dot u e ∣
segment-width e ue u p = double-inj
  (trans (projection-width-twice (segment e ue) u p)
         (trans (cong (λ w → ∣ dot u e ∣ + (w + 0ℚ)) (trans (cong ∣_∣ (dot-neg′ u e)) (Q.∣-p∣≡∣p∣ (dot u e))))
                (trans (cong (∣ dot u e ∣ +_) (Q.+-identityʳ ∣ dot u e ∣)) refl)))
