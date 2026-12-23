{-# OPTIONS --safe --without-K #-}
-- RatHull (Arithmetic.A10Finite) of a non-collinear list of rational points.
--
-- Arithmetic.HullPolygon.hullPolygon gives a polygon whose vertex hull is the
-- hull of the list, but forgets that the vertices are points of the list.
-- `hullPolygon-sites` (the lemma `core` of HullPolygon, applied to the sorted
-- list) keeps it. A `RatHull Z` also needs `NonCollinear` for the vertices:
--
--   noncol-vertices   if Z lies in the hull of V and Z is non-collinear,
--                     then V is non-collinear.
--
-- Proof. If V were collinear, every point of its hull lies on one extreme
-- segment [a, c] of V (Arithmetic.PlanarHullCollinear.hull⊆seg). Three points
-- of one segment have orientation 0 (`seg-collinear`), so Z would be
-- collinear.
--
--   ratHull   RatHull Z for every non-collinear nonempty list Z.
--   nc-mono   a non-collinear list stays non-collinear in a larger one.
module Arithmetic.RatHullOf where

open import Arithmetic.A10Finite using (RatHull)
open import Arithmetic.ConvexSplit using (Point; add; diff; scale)
open import Arithmetic.HullPolygon using (core)
open import Arithmetic.LexOrder using (sort; sort-nonempty; sort-sorted; ∈-sort; sort-∈; _<ˡ_)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHullCollinear using (Collinear; ¬nc⇒collinear; extreme-pair; hull⊆seg; nc?; ExtremePair)
open import Arithmetic.PlanarSeparationInstance using (conv→hull)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.ProjectionChain using (Polygon; Vec; vertices; edges)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Arithmetic.Segment using (Seg)
open import Arithmetic.ClipStep using (Hull)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (Σ; ∃; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)

------------------------------------------------------------------------
-- Collinearity

-- Three points of one segment are collinear.
seg-collinear : ∀ {a c : Point} {p q r : Point} → Seg a c p → Seg a c q → Seg a c r → orient p q r ≡ 0ℚ
seg-collinear {a₁ , a₂} {c₁ , c₂} (s , _ , _ , refl) (t , _ , _ , refl) (u , _ , _ , refl) =
  go a₁ a₂ c₁ c₂ s t u
  where
  go : ∀ a₁ a₂ c₁ c₂ s t u →
    (((a₁ + t * (c₁ - a₁)) - (a₁ + s * (c₁ - a₁))) * ((a₂ + u * (c₂ - a₂)) - (a₂ + s * (c₂ - a₂)))
     - ((a₂ + t * (c₂ - a₂)) - (a₂ + s * (c₂ - a₂))) * ((a₁ + u * (c₁ - a₁)) - (a₁ + s * (c₁ - a₁)))) ≡ 0ℚ
  go = solve-∀

-- A non-collinear list stays non-collinear in a larger list.
nc-mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → NonCollinear Z → NonCollinear Z′
nc-mono sub (p , q , r , p∈ , q∈ , r∈ , nz) = p , q , r , sub p∈ , sub q∈ , sub r∈ , nz

open Calc QPlane using (Conv)

-- Points of a non-collinear list in the hull of V make V non-collinear.
noncol-hull : ∀ {Z V v} → v ∈ V → (∀ {z} → z ∈ Z → InHull V z) → NonCollinear Z → NonCollinear V
noncol-hull {Z} {V} {v} v∈ cov ncZ = go (nc? V)
  where
  go : Dec (NonCollinear V) → NonCollinear V
  go (yes nc) = nc
  go (no ¬nc) = ⊥-elim (absurd ncZ (extreme-pair (¬nc⇒collinear ¬nc) v∈))
    where
    absurd : NonCollinear Z → (Σ Point λ a → Σ Point λ c → ExtremePair V a c) → ⊥
    absurd (p , q , r , p∈ , q∈ , r∈ , nz) (a , c , ep) =
      nz (seg-collinear {a} {c} (hull⊆seg col ep (cov p∈)) (hull⊆seg col ep (cov q∈)) (hull⊆seg col ep (cov r∈)))
      where col = ¬nc⇒collinear ¬nc

------------------------------------------------------------------------
-- Hull polygon with its vertices among the points

HS : List Point → Set
HS Z = ∃ λ (P : Polygon) → ∃ λ (p : Vec) →
  (∀ {z} → z ∈ vertices p (edges P) → z ∈ Z) × (∀ {z} → z ∈ Z → Hull P p z)

private
  sorted-HS : ∀ {Z s₀ ss} → (∀ {z} → z ∈ (s₀ ∷ ss) → z ∈ Z) → (∀ {z} → z ∈ Z → z ∈ (s₀ ∷ ss)) →
    (∃ λ (P : Polygon) → (∀ {x} → x ∈ vertices s₀ (edges P) → x ∈ (s₀ ∷ ss)) ×
      (∀ {z} → z ∈ (s₀ ∷ ss) → Conv (∈L (vertices s₀ (edges P))) z)) → HS Z
  sorted-HS ⊆Z Z⊆ (P , V⊆ , cover) = P , _ , (λ m → ⊆Z (V⊆ m)) , λ zm → cover (Z⊆ zm)

hullPolygon-sites : ∀ x L → HS (x ∷ L)
hullPolygon-sites x L = from-sorted (sort-nonempty x L)
  where
  from-sorted : (∃ λ s₀ → ∃ λ ss → sort (x ∷ L) ≡ s₀ ∷ ss) → HS (x ∷ L)
  from-sorted (s₀ , ss , eq) = sorted-HS (λ m → sort-∈ (x ∷ L) (subst (_ ∈_) (sym eq) m))
    (λ m → subst (_ ∈_) eq (∈-sort (x ∷ L) m)) (core s₀ ss (subst (AllPairs _<ˡ_) eq (sort-sorted (x ∷ L))))

start-in : ∀ q es → q ∈ vertices q es
start-in q [] = here refl
start-in q (e ∷ es) = here refl

ratHull-from : ∀ {x L} → HS (x ∷ L) → NonCollinear (x ∷ L) → RatHull (x ∷ L)
ratHull-from {x} {L} (P , p , V⊆Z , cov) nc = record
  { poly = P ; start = p ; sites = V⊆Z ; covers = cov
  ; noncol = noncol-hull {Z = x ∷ L} {V = vertices p (edges P)} {v = p} (start-in p (edges P)) (λ zm → conv→hull (cov zm)) nc
  }

-- Theorem. A non-collinear nonempty list has a RatHull.
ratHull : ∀ x L → NonCollinear (x ∷ L) → RatHull (x ∷ L)
ratHull x L = ratHull-from (hullPolygon-sites x L)
