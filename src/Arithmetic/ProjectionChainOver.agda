{-# OPTIONS --safe --without-K #-}
-- Edge projections of an angle-sorted polygon over an ordered domain K form a
-- unimodal chain.
--
-- Vectors are pairs of elements of K. A polygon is a list of edge vectors
-- eᵢ ∈ K² of sum zero, sorted by angle in a counterclockwise turn:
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
-- Unimodal (Arithmetic.ChainSpreadOver). In the half `up`, pairs x before y
-- with ⟨u,x⟩ < 0 < ⟨u,y⟩ force u₁ < 0 and pairs with ⟨u,x⟩ > 0 > ⟨u,y⟩ force
-- u₁ > 0; in `lo` the roles swap because −e is Upper. So for u₁ ≥ 0 the half
-- `up` has no negative before positive and `lo` has no positive before
-- negative (Arithmetic.SignSplitOver), giving blocks + − − +; for u₁ ≤ 0 the
-- blocks are − + + −.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedOperations using (Operations; module Laws)

module Arithmetic.ProjectionChainOver (K : OrderedDomain) (Op : Operations K) where

open import Arithmetic.ChainSpreadOver K Op
open import Arithmetic.SignSplitOver K Op
import Data.Integer.Base as ℤ
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Properties using (++-assoc; map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; map⁻)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open OrderedDomain K
open Operations Op using (_<_; ∣_∣)
private module Q = Laws K Op
open Lemmas.S K using (solve; _:+_; _:*_; :-_; _:=_; con)

Vec : Set
Vec = Carrier × Carrier

dot cross : Vec → Vec → Carrier
dot   (u₁ , u₂) (e₁ , e₂) = u₁ * e₁ + u₂ * e₂
cross (x₁ , x₂) (y₁ , y₂) = x₁ * y₂ + - (x₂ * y₁)

neg : Vec → Vec
neg (e₁ , e₂) = - e₁ , - e₂

Upper : Vec → Set
Upper (e₁ , e₂) = 0# < e₂ ⊎ (e₂ ≡ 0# × 0# < e₁)

------------------------------------------------------------------------
-- Sign helpers

private
  0≤upper₂ : ∀ {x₁ x₂} → Upper (x₁ , x₂) → 0# ≤ x₂
  0≤upper₂ (inj₁ h)         = Q.<⇒≤ h
  0≤upper₂ (inj₂ (refl , _)) = Q.≤-refl

  cramer : ∀ u₁ u₂ x₁ x₂ y₁ y₂ →
    (x₁ * y₂ + - (x₂ * y₁)) * u₁ ≡ (u₁ * x₁ + u₂ * x₂) * y₂ + (- (u₁ * y₁ + u₂ * y₂)) * x₂
  cramer = λ u₁ u₂ x₁ x₂ y₁ y₂ → solve 6 (λ u₁ u₂ x₁ x₂ y₁ y₂ → (x₁ :* y₂ :+ (:- (x₂ :* y₁))) :* u₁ := (u₁ :* x₁ :+ u₂ :* x₂) :* y₂ :+ (:- (u₁ :* y₁ :+ u₂ :* y₂)) :* x₂) refl u₁ u₂ x₁ x₂ y₁ y₂

  dot-neg : ∀ u₁ u₂ x₁ x₂ → (- u₁) * x₁ + (- u₂) * x₂ ≡ - (u₁ * x₁ + u₂ * x₂)
  dot-neg = λ u₁ u₂ x₁ x₂ → solve 4 (λ u₁ u₂ x₁ x₂ → (:- u₁) :* x₁ :+ (:- u₂) :* x₂ := (:- (u₁ :* x₁ :+ u₂ :* x₂))) refl u₁ u₂ x₁ x₂

  dot-zero₂ : ∀ u₁ u₂ x₁ → u₁ * x₁ + u₂ * 0# ≡ u₁ * x₁
  dot-zero₂ = λ u₁ u₂ x₁ → solve 3 (λ u₁ u₂ x₁ → u₁ :* x₁ :+ u₂ :* con (ℤ.+ 0) := u₁ :* x₁) refl u₁ u₂ x₁

------------------------------------------------------------------------
-- Cone lemma

-- Positive entry first, negative second: u₁ > 0.
descent : ∀ u x y → Upper x → Upper y → 0# ≤ cross x y →
  0# < dot u x → dot u y < 0# → 0# < proj₁ u
descent (u₁ , u₂) (x₁ , x₂) (y₁ , y₂) ux uy c gx gy with 0# Q.<? u₁
... | yes 0<u₁ = 0<u₁
... | no ¬0<u₁ = contradiction-case (Q.≮⇒≥ ¬0<u₁)
  where
  g = dot (u₁ , u₂) (x₁ , x₂)
  h = dot (u₁ , u₂) (y₁ , y₂)
  t₁ t₂ : Carrier
  t₁ = g * y₂
  t₂ = (- h) * x₂

  ident : (x₁ * y₂ + - (x₂ * y₁)) * u₁ ≡ t₁ + t₂
  ident = cramer u₁ u₂ x₁ x₂ y₁ y₂

  0≤t₁ : 0# ≤ t₁
  0≤t₁ = Q.mul⁺ (Q.<⇒≤ gx) (0≤upper₂ uy)

  0<-h : 0# < - h
  0<-h = Q.0<neg gy

  sum≤0 : u₁ ≤ 0# → t₁ + t₂ ≤ 0#
  sum≤0 u₁≤0 = Q.≤-trans (Q.≤-reflexive (sym ident)) (Q.*-nonneg-nonpos c u₁≤0)

  contradiction-case : u₁ ≤ 0# → 0# < u₁
  contradiction-case u₁≤0 = by-upper ux u₁≤0
    where
    by-upper : Upper (x₁ , x₂) → u₁ ≤ 0# → 0# < u₁
    by-upper ux u₁≤0 with ux
    ... | inj₁ 0<x₂ =
      contradiction
        (Q.<-≤-trans (Q.*-pos 0<-h 0<x₂)
          (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ t₂))) (Q.+-monoˡ-≤ t₂ 0≤t₁)))
        (Q.≤⇒≯ (sum≤0 u₁≤0))
    ... | inj₂ (refl , 0<x₁) =
      contradiction gx
        (Q.≤⇒≯ (Q.≤-trans (Q.≤-reflexive (dot-zero₂ u₁ u₂ x₁))
                  (Q.≤-trans (Q.≤-reflexive (Q.*-comm u₁ x₁)) (Q.*-nonneg-nonpos (Q.<⇒≤ 0<x₁) u₁≤0))))

-- Negative entry first, positive second: u₁ < 0.
ascent : ∀ u x y → Upper x → Upper y → 0# ≤ cross x y →
  dot u x < 0# → 0# < dot u y → proj₁ u < 0#
ascent (u₁ , u₂) x@(x₁ , x₂) y@(y₁ , y₂) ux uy c gx gy =
  Q.0<neg⇒<0 u₁ (descent (- u₁ , - u₂) x y ux uy c
    (subst (0# <_) (sym (dot-neg u₁ u₂ x₁ x₂)) (Q.0<neg gx))
    (subst (_< 0#) (sym (dot-neg u₁ u₂ y₁ y₂)) (Q.neg<0 gy)))

------------------------------------------------------------------------
-- Polygons

Sorted : Vec → Vec → Set
Sorted x y = 0# ≤ cross x y

vecSum : List Vec → Vec
vecSum []             = 0# , 0#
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
    closed    : vecSum (up ++ lo) ≡ (0# , 0#)

  edges : List Vec
  edges = up ++ lo

open Polygon public

private
  cross-neg : ∀ x y → cross (neg x) (neg y) ≡ cross x y
  cross-neg (x₁ , x₂) (y₁ , y₂) = lem x₁ x₂ y₁ y₂
    where
    lem : ∀ x₁ x₂ y₁ y₂ → (- x₁) * (- y₂) + - ((- x₂) * (- y₁)) ≡ x₁ * y₂ + - (x₂ * y₁)
    lem = λ x₁ x₂ y₁ y₂ → solve 4 (λ x₁ x₂ y₁ y₂ → (:- x₁) :* (:- y₂) :+ :- ((:- x₂) :* (:- y₁)) := x₁ :* y₂ :+ (:- (x₂ :* y₁))) refl x₁ x₂ y₁ y₂

  dot-neg′ : ∀ u e → dot u (neg e) ≡ - dot u e
  dot-neg′ (u₁ , u₂) (e₁ , e₂) = lem u₁ u₂ e₁ e₂
    where
    lem : ∀ u₁ u₂ e₁ e₂ → u₁ * (- e₁) + u₂ * (- e₂) ≡ - (u₁ * e₁ + u₂ * e₂)
    lem = λ u₁ u₂ e₁ e₂ → solve 4 (λ u₁ u₂ e₁ e₂ → u₁ :* (:- e₁) :+ u₂ :* (:- e₂) := (:- (u₁ :* e₁ :+ u₂ :* e₂))) refl u₁ u₂ e₁ e₂

  -- A pair condition on projections, derived from a condition on every
  -- sorted pair, lifts to AllPairs over the mapped list.
  module _ {U : Vec → Set} {R : Carrier → Carrier → Set} (g : Vec → Carrier)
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

  up-noRise : ¬ (u₁ < 0#) → ∀ {E} → All Upper E → AllPairs Sorted E → AllPairs NoRise (map (dot u) E)
  up-noRise n = pairs (dot u) (λ ux uy s (gx , gy) → n (ascent u _ _ ux uy s gx gy))

  up-noFall : ¬ (0# < u₁) → ∀ {E} → All Upper E → AllPairs Sorted E → AllPairs NoFall (map (dot u) E)
  up-noFall n = pairs (dot u) (λ ux uy s (gx , gy) → n (descent u _ _ ux uy s gx gy))

  lo-noFall : ¬ (u₁ < 0#) → ∀ {E} → All (λ e → Upper (neg e)) E → AllPairs Sorted E → AllPairs NoFall (map (dot u) E)
  lo-noFall n = pairs (dot u) (λ {x} {y} ux uy s (gx , gy) →
    n (ascent u (neg x) (neg y) ux uy (subst (0# ≤_) (sym (cross-neg x y)) s)
         (subst (_< 0#) (sym (dot-neg′ u x)) (Q.neg<0 gx))
         (subst (0# <_) (sym (dot-neg′ u y)) (Q.0<neg gy))))

  lo-noRise : ¬ (0# < u₁) → ∀ {E} → All (λ e → Upper (neg e)) E → AllPairs Sorted E → AllPairs NoRise (map (dot u) E)
  lo-noRise n = pairs (dot u) (λ {x} {y} ux uy s (gx , gy) →
    n (descent u (neg x) (neg y) ux uy (subst (0# ≤_) (sym (cross-neg x y)) s)
         (subst (0# <_) (sym (dot-neg′ u x)) (Q.0<neg gx))
         (subst (_< 0#) (sym (dot-neg′ u y)) (Q.neg<0 gy))))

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
unimodal-edges P u with 0# Q.≤? proj₁ u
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
    lem = λ u₁ u₂ p₁ p₂ e₁ e₂ → solve 6 (λ u₁ u₂ p₁ p₂ e₁ e₂ → u₁ :* (p₁ :+ e₁) :+ u₂ :* (p₂ :+ e₂) := (u₁ :* p₁ :+ u₂ :* p₂) :+ (u₁ :* e₁ :+ u₂ :* e₂)) refl u₁ u₂ p₁ p₂ e₁ e₂

  dot-vertices : ∀ u p es → map (dot u) (vertices p es) ≡ chain (dot u p) (map (dot u) es)
  dot-vertices u p []        = refl
  dot-vertices u p (e ∷ es)  =
    cong₂ _∷_ refl (trans (dot-vertices u _ es) (cong (λ s → chain s (map (dot u) es)) (dot-add u p e)))

  dot-sum : ∀ u es → sumK (map (dot u) es) ≡ dot u (vecSum es)
  dot-sum u []              = sym (lem (proj₁ u) (proj₂ u))
    where
    lem : ∀ u₁ u₂ → u₁ * 0# + u₂ * 0# ≡ 0#
    lem = λ u₁ u₂ → solve 2 (λ u₁ u₂ → u₁ :* con (ℤ.+ 0) :+ u₂ :* con (ℤ.+ 0) := con (ℤ.+ 0)) refl u₁ u₂
  dot-sum u ((e₁ , e₂) ∷ es) = trans (cong (dot u (e₁ , e₂) +_) (dot-sum u es)) (sym (lem (proj₁ u) (proj₂ u) e₁ e₂ (vecSum es)))
    where
    lem : ∀ u₁ u₂ e₁ e₂ v → u₁ * (e₁ + proj₁ v) + u₂ * (e₂ + proj₂ v)
                              ≡ (u₁ * e₁ + u₂ * e₂) + (u₁ * proj₁ v + u₂ * proj₂ v)
    lem u₁ u₂ e₁ e₂ (v₁ , v₂) = lem′ u₁ u₂ e₁ e₂ v₁ v₂
      where
      lem′ : ∀ u₁ u₂ e₁ e₂ v₁ v₂ → u₁ * (e₁ + v₁) + u₂ * (e₂ + v₂)
                                  ≡ (u₁ * e₁ + u₂ * e₂) + (u₁ * v₁ + u₂ * v₂)
      lem′ = λ u₁ u₂ e₁ e₂ v₁ v₂ → solve 6 (λ u₁ u₂ e₁ e₂ v₁ v₂ → u₁ :* (e₁ :+ v₁) :+ u₂ :* (e₂ :+ v₂) := (u₁ :* e₁ :+ u₂ :* e₂) :+ (u₁ :* v₁ :+ u₂ :* v₂)) refl u₁ u₂ e₁ e₂ v₁ v₂

  closed-sum : ∀ (P : Polygon) u → sumK (map (dot u) (edges P)) ≡ 0#
  closed-sum P u = trans (dot-sum u (edges P)) (trans (cong (dot u) (closed P)) (lem (proj₁ u) (proj₂ u)))
    where
    lem : ∀ u₁ u₂ → u₁ * 0# + u₂ * 0# ≡ 0#
    lem = λ u₁ u₂ → solve 2 (λ u₁ u₂ → u₁ :* con (ℤ.+ 0) :+ u₂ :* con (ℤ.+ 0) := con (ℤ.+ 0)) refl u₁ u₂

-- Largest and smallest value of ⟨u,·⟩ over the vertices of the walk from p.
maxProj minProj : Polygon → Vec → Vec → Carrier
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
  (maxProj P u p + - minProj P u p) + (maxProj P u p + - minProj P u p)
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
  neg-neg-vec : ∀ e → neg (neg e) ≡ e
  neg-neg-vec (e₁ , e₂) = cong₂ _,_ (Q.neg-involutive e₁) (Q.neg-involutive e₂)

  zero-sum : ∀ a → a + (- a + 0#) ≡ 0#
  zero-sum = λ a → solve 1 (λ a → a :+ (:- a :+ con (ℤ.+ 0)) := con (ℤ.+ 0)) refl a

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
  maxProj (segment e ue) u p + - minProj (segment e ue) u p ≡ ∣ dot u e ∣
segment-width e ue u p = Q.double-inj
  (trans (projection-width-twice (segment e ue) u p)
         (trans (cong (λ w → ∣ dot u e ∣ + (w + 0#)) (trans (cong ∣_∣ (dot-neg′ u e)) (Q.∣-p∣≡∣p∣ (dot u e))))
                (trans (cong (∣ dot u e ∣ +_) (Q.+-identityʳ ∣ dot u e ∣)) refl)))

-- The edge projections of a closed polygon sum to zero.
edge-sum-zero : ∀ P u → sumK (map (dot u) (edges P)) ≡ 0#
edge-sum-zero = closed-sum
