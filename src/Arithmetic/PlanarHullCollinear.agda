{-# OPTIONS --safe --without-K #-}
-- The planar hull equals the intersection of its edge regions, for every
-- nonempty finite list of rational points.
--
-- Non-collinear Z: the regions are the edge half-planes of
-- Arithmetic.PlanarHullEdges (`hull⇔edges`).
--
-- Collinear Z (this includes singletons and lists with repeated points): the
-- edges are the extreme pairs (a, c) of Z, that is a, c ∈ Z with every
-- z ∈ Z on the segment [a, c] (`ExtremePair`). The region of such an edge is
-- the segment [a, c] itself. By Arithmetic.Segment.between, x ∈ [a, c] iff
-- a = c = x, or orient a c x = 0 together with the two end half-planes
-- dot (c−a) (x−a) ≥ 0 and dot (a−c) (x−c) ≥ 0. Every collinear nonempty list
-- has an extreme pair (`extreme-pair`, by induction on the list using
-- Arithmetic.CollinearBetween.collinear-between), and every extreme pair gives
-- the same segment, conv Z (`hull⇔collinear-edges`).
--
-- Theorem `hull⇔edges-total`. For z₀ ∈ Z, x ∈ conv Z iff x lies in the edge
-- region of Z, where the region is chosen by the decision `nc?` of
-- non-collinearity. The empty list is excluded: it has no extreme pair.
module Arithmetic.PlanarHullCollinear where

open import Arithmetic.CollinearBetween using (collinear-between; seg-sym)
open import Arithmetic.BarycentricDec using (Bary)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHull using (InHull; seg-sub)
open import Arithmetic.PlanarHullDec using (SW; hull-small)
open import Arithmetic.PlanarHullEdges using (InEdgeHalfPlanes; hull⇔edges)
open import Arithmetic.Segment using (Seg; seg-left; seg-right)
open import Arithmetic.PlanarHull using (hull-seg)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
import Data.List.Relation.Unary.Any as Any
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?; decidable-stable)
open import Relation.Nullary.Negation.Core using (¬_)

-- All triples of Z are collinear.
Collinear : List Point → Set
Collinear Z = ∀ {p q r} → p ∈ Z → q ∈ Z → r ∈ Z → orient p q r ≡ 0ℚ

-- a, c ∈ Z and Z ⊆ [a, c].
ExtremePair : List Point → Point → Point → Set
ExtremePair Z a c = a ∈ Z × c ∈ Z × (∀ {z} → z ∈ Z → Seg a c z)

-- x lies on every extreme segment of Z.
CollinearEdges : List Point → Point → Set
CollinearEdges Z x = ∀ {a c} → ExtremePair Z a c → Seg a c x

private
  witness : ∀ {A : List Point} {P : Point → Set} → Any P A → Σ Point λ p → p ∈ A × P p
  witness (here h) = _ , here refl , h
  witness (there a) with witness a
  ... | p , m , h = p , there m , h

  at : ∀ {A : List Point} {p} {P : Point → Set} → p ∈ A → P p → Any P A
  at m h = Any.map (λ { refl → h }) m

¬nc⇒collinear : ∀ {Z} → ¬ NonCollinear Z → Collinear Z
¬nc⇒collinear {Z} ¬nc {p} {q} {r} p∈ q∈ r∈ =
  decidable-stable (orient p q r Q.≟ 0ℚ) (λ nz → ¬nc (p , q , r , p∈ , q∈ , r∈ , nz))

-- Extending a pair that covers z₀ and a sublist L of Z.
private
  Cover : List Point → Point → Point → Point → List Point → Set
  Cover Z z₀ a c L = a ∈ Z × c ∈ Z × Seg a c z₀ × (∀ {w} → w ∈ L → Seg a c w)

  step : ∀ {Z z₀ a c z L} → Collinear Z → z ∈ Z → Cover Z z₀ a c L → Σ Point λ a′ → Σ Point λ c′ → Cover Z z₀ a′ c′ (z ∷ L)
  step {Z} {z₀} {a} {c} {z} {L} col z∈ (a∈ , c∈ , s₀ , sL) = pick (collinear-between a c z (col a∈ c∈ z∈))
    where
    pick : Seg c z a ⊎ Seg z a c ⊎ Seg a c z → Σ Point λ a′ → Σ Point λ c′ → Cover Z z₀ a′ c′ (z ∷ L)
    -- a ∈ [z, c]: the new pair is (z, c)
    pick (inj₁ s) = z , c , z∈ , c∈ , s₀′ , cons
      where
      sa : Seg z c a
      sa = seg-sym {c} {z} {a} s
      s₀′ : Seg z c z₀
      s₀′ = seg-sub {p = z} {q = c} {r₁ = a} {r₂ = c} {r = z₀} sa (seg-right z c) s₀
      cons : ∀ {w} → w ∈ z ∷ L → Seg z c w
      cons (here refl) = seg-left z c
      cons {w} (there w∈) = seg-sub {p = z} {q = c} {r₁ = a} {r₂ = c} {r = w} sa (seg-right z c) (sL w∈)
    -- c ∈ [a, z]: the new pair is (a, z)
    pick (inj₂ (inj₁ s)) = a , z , a∈ , z∈ , seg-sub {p = a} {q = z} {r₁ = a} {r₂ = c} {r = z₀} (seg-left a z) sc s₀ , cons
      where
      sc : Seg a z c
      sc = seg-sym {z} {a} {c} s
      cons : ∀ {w} → w ∈ z ∷ L → Seg a z w
      cons (here refl) = seg-right a z
      cons {w} (there w∈) = seg-sub {p = a} {q = z} {r₁ = a} {r₂ = c} {r = w} (seg-left a z) sc (sL w∈)
    -- z ∈ [a, c]: keep (a, c)
    pick (inj₂ (inj₂ s)) = a , c , a∈ , c∈ , s₀ , cons
      where
      cons : ∀ {w} → w ∈ z ∷ L → Seg a c w
      cons (here refl) = s
      cons (there w∈) = sL w∈

  cover : ∀ {Z z₀} → Collinear Z → z₀ ∈ Z → ∀ L → (∀ {w} → w ∈ L → w ∈ Z) →
    Σ Point λ a → Σ Point λ c → Cover Z z₀ a c L
  cover {z₀ = z₀} col z₀∈ [] _ = z₀ , z₀ , z₀∈ , z₀∈ , seg-left z₀ z₀ , λ ()
  cover col z₀∈ (z ∷ L) sub with cover col z₀∈ L (λ w∈ → sub (there w∈))
  ... | a , c , cv = step col (sub (here refl)) cv

-- Every nonempty collinear list has an extreme pair.
extreme-pair : ∀ {Z z₀} → Collinear Z → z₀ ∈ Z → Σ Point λ a → Σ Point λ c → ExtremePair Z a c
extreme-pair {Z} col z₀∈ with cover col z₀∈ Z (λ w∈ → w∈)
... | a , c , a∈ , c∈ , _ , sZ = a , c , a∈ , c∈ , sZ

-- The hull of a collinear list lies in every extreme segment (Carathéodory
-- reduction: a point, a segment of two points, or a nondegenerate triangle,
-- which collinearity excludes).
hull⊆seg : ∀ {Z x a c} → Collinear Z → ExtremePair Z a c → InHull Z x → Seg a c x
hull⊆seg {Z} {x} {a} {c} col (_ , _ , sZ) h = go (hull-small h)
  where
  go : SW Z x → Seg a c x
  go (inj₁ x∈) = sZ x∈
  go (inj₂ (inj₁ s)) = seg-case (witness {P = λ p → Any (λ q → Seg p q x) Z} s)
    where
    seg-case : Σ Point (λ p → p ∈ Z × Any (λ q → Seg p q x) Z) → Seg a c x
    seg-case (p , p∈ , s′) = seg-case′ p∈ (witness {P = λ q → Seg p q x} s′)
      where
      seg-case′ : p ∈ Z → Σ Point (λ q → q ∈ Z × Seg p q x) → Seg a c x
      seg-case′ p∈ (q , q∈ , spq) = seg-sub {p = a} {q = c} {r₁ = p} {r₂ = q} {r = x} (sZ p∈) (sZ q∈) spq
  go (inj₂ (inj₂ t)) = tri-case (witness {P = λ p → Any (λ q → Any (λ r → (¬ orient p q r ≡ 0ℚ) × Bary p q r x) Z) Z} t)
    where
    tri-case : Σ Point (λ p → p ∈ Z × Any (λ q → Any (λ r → (¬ orient p q r ≡ 0ℚ) × Bary p q r x) Z) Z) → Seg a c x
    tri-case (p , p∈ , t′) = tri-case′ p∈ (witness {P = λ q → Any (λ r → (¬ orient p q r ≡ 0ℚ) × Bary p q r x) Z} t′)
      where
      tri-case′ : p ∈ Z → Σ Point (λ q → q ∈ Z × Any (λ r → (¬ orient p q r ≡ 0ℚ) × Bary p q r x) Z) → Seg a c x
      tri-case′ p∈ (q , q∈ , t″) = tri-case″ (witness {P = λ r → (¬ orient p q r ≡ 0ℚ) × Bary p q r x} t″)
        where
        tri-case″ : Σ Point (λ r → r ∈ Z × ((¬ orient p q r ≡ 0ℚ) × Bary p q r x)) → Seg a c x
        tri-case″ (r , r∈ , nz , _) = ⊥-elim (nz (col p∈ q∈ r∈))

-- Theorem. For collinear Z with a point z₀, x ∈ conv Z iff x lies on every
-- extreme segment of Z.
hull⇔collinear-edges : ∀ {Z z₀ x} → Collinear Z → z₀ ∈ Z →
  (InHull Z x → CollinearEdges Z x) × (CollinearEdges Z x → InHull Z x)
hull⇔collinear-edges {Z} {z₀} {x} col z₀∈ =
  (λ h ep → hull⊆seg col ep h) , (λ e → go (extreme-pair col z₀∈) e)
  where
  go : (Σ Point λ a → Σ Point λ c → ExtremePair Z a c) → CollinearEdges Z x → InHull Z x
  go (a , c , ep@(a∈ , c∈ , _)) e = hull-seg a∈ c∈ (e ep)

-- Decision of non-collinearity.
nc? : ∀ Z → Dec (NonCollinear Z)
nc? Z = go (any? (λ p → any? (λ q → any? (λ r → ¬? (orient p q r Q.≟ 0ℚ)) Z) Z) Z)
  where
  go : Dec (Any (λ p → Any (λ q → Any (λ r → ¬ orient p q r ≡ 0ℚ) Z) Z) Z) → Dec (NonCollinear Z)
  go (yes a) = yes (unpack a)
    where
    unpack : Any (λ p → Any (λ q → Any (λ r → ¬ orient p q r ≡ 0ℚ) Z) Z) Z → NonCollinear Z
    unpack a with witness a
    ... | p , p∈ , b with witness b
    ...   | q , q∈ , c with witness c
    ...     | r , r∈ , nz = p , q , r , p∈ , q∈ , r∈ , nz
  go (no ¬a) = no (λ { (p , q , r , p∈ , q∈ , r∈ , nz) → ¬a (at p∈ (at q∈ (at r∈ nz))) })

-- The edge region of Z, chosen by the decision on non-collinearity.
EdgeRegion : ∀ Z → Dec (NonCollinear Z) → Point → Set
EdgeRegion Z (yes _) x = InEdgeHalfPlanes Z x
EdgeRegion Z (no _) x = CollinearEdges Z x

Edges : List Point → Point → Set
Edges Z x = EdgeRegion Z (nc? Z) x

private
  total : ∀ {Z z₀ x} (d : Dec (NonCollinear Z)) → z₀ ∈ Z →
    (InHull Z x → EdgeRegion Z d x) × (EdgeRegion Z d x → InHull Z x)
  total (yes nc) _ = hull⇔edges nc
  total (no ¬nc) z₀∈ = hull⇔collinear-edges (¬nc⇒collinear ¬nc) z₀∈

hull⇔edges-total : ∀ {Z z₀} → z₀ ∈ Z → ∀ x → (InHull Z x → Edges Z x) × (Edges Z x → InHull Z x)
hull⇔edges-total {Z} z₀∈ x = total (nc? Z) z₀∈
