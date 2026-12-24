{-# OPTIONS --safe --without-K #-}
-- A certified polygon for every finite nonempty set of rational points.
--
-- Theorem `hullPolygon`. For every nonempty list L of rational points there is
-- an angle-sorted `Polygon` P (Arithmetic.ProjectionChain) and a start point p
-- with
--     conv L = conv (vertices p (edges P)).
-- Degenerate sets need no separate case: one point gives the polygon without
-- edges, collinear points the two-edge polygon e, −e.
--
-- Algorithm (monotone chain, Andrew 1979). Sort L by height, then abscissa,
-- without repetitions (Arithmetic.LexOrder). The right chain is built from
-- the sorted list with `push` (Arithmetic.HullChain); the left chain is the
-- same construction applied to the reversed list. The edges of the right chain
-- are `Upper` and strictly left turning, hence angle-sorted by
-- Arithmetic.AngularOrder.sorted-trans; the left chain gives the `lo` edges.
-- The vertices lie in L. Every point of L lies in the slab of a right edge and
-- of a left edge, which `Arithmetic.HullBetween.between` places in the hull of
-- the four end points.
--
-- Reference: A. M. Andrew, Another efficient algorithm for convex hulls in two
-- dimensions, Information Processing Letters 9 (1979) 216–219.
module Arithmetic.HullPolygon where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; diff)
import Arithmetic.HullBetween as HB
import Arithmetic.HullChain as HC
import Arithmetic.HullEdges as HE
open import Arithmetic.HullPop
open import Arithmetic.HullPopNeg
open import Arithmetic.LexOrder
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.WalkVertices using (vertices-split; vertices-join₁; vertices-join₂)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; up; lo; vertices; vecSum)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; []; _∷_; _++_; _∷ʳ_; reverse)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (unfold-reverse)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-reverse; ∈-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem)

module RC = HC _<ˡ_ <ˡ-trans pop₁ pop₂
module DC = HC _>ˡ_ >ˡ-trans pop₁ᵒ pop₂ᵒ

-- A polygon whose vertex hull is the hull of L.
record HullRep (L : List Point) : Set where
  field
    poly : Polygon
    base : Vec
    to   : ∀ {x} → Conv (∈L L) x → Conv (∈L (vertices base (edges poly))) x
    from : ∀ {x} → Conv (∈L (vertices base (edges poly))) x → Conv (∈L L) x

------------------------------------------------------------------------
-- Lists

private
  all-rev : ∀ {P : Point → Set} {xs} → All P xs → All P (reverse xs)
  all-rev [] = []
  all-rev {P} {x ∷ xs} (p ∷ ps) = subst (All P) (sym (unfold-reverse x xs)) (AllP.++⁺ (all-rev ps) (p ∷ []))

  ap-snoc : ∀ {S : Point → Point → Set} {x ys} → AllPairs S ys → All (λ y → S y x) ys → AllPairs S (ys ++ x ∷ [])
  ap-snoc [] _ = [] ∷ []
  ap-snoc {x = x} (h ∷ hs) (s ∷ ss) = AllP.++⁺ h (s ∷ []) ∷ ap-snoc hs ss

  ap-rev : ∀ {xs} → AllPairs _<ˡ_ xs → AllPairs _>ˡ_ (reverse xs)
  ap-rev [] = []
  ap-rev {x ∷ xs} (h ∷ hs) = subst (AllPairs _>ˡ_) (sym (unfold-reverse x xs)) (ap-snoc (ap-rev hs) (all-rev h))

  bot-snoc : ∀ z ys x → HE.bot z (ys ++ x ∷ []) ≡ x
  bot-snoc z [] x = refl
  bot-snoc z (y ∷ ys) x = bot-snoc y ys x

  rev-ends : ∀ x xs → ∃ λ rest → reverse (x ∷ xs) ≡ HE.bot x xs ∷ rest × HE.bot (HE.bot x xs) rest ≡ x
  rev-ends x [] = [] , refl , refl
  rev-ends x (y ∷ xs) with rev-ends y xs
  ... | rest , eq , bt = rest ∷ʳ x
    , trans (unfold-reverse x (y ∷ xs)) (cong (_∷ʳ x) eq)
    , bot-snoc (HE.bot y xs) rest x

  ∈-rev : ∀ {z : Point} (xs : List Point) → z ∈ xs → z ∈ reverse xs
  ∈-rev xs m = ∈-resp-↭ (↭-sym (↭-reverse xs)) m

  rev-∈ : ∀ {z : Point} (xs : List Point) → z ∈ reverse xs → z ∈ xs
  rev-∈ xs m = ∈-resp-↭ (↭-reverse xs) m

  vecSum≡sumV : ∀ E → vecSum E ≡ sumV E
  vecSum≡sumV [] = refl
  vecSum≡sumV (e ∷ es) = cong (add e) (vecSum≡sumV es)

  closing : ∀ a m → add (diff m a) (diff a m) ≡ (0ℚ , 0ℚ)
  closing (a₁ , a₂) (m₁ , m₂) = cong₂ _,_ (lem a₁ m₁) (lem a₂ m₂)
    where
    lem : ∀ a m → (m - a) + (a - m) ≡ 0ℚ
    lem = solve-∀

------------------------------------------------------------------------
-- The polygon of a right chain a ∷ C (up) and a left chain m ∷ D (down)

-- z lies in the slab of an edge p → q between points of L, on its left.
Slab : (Point → Point → Set) → List Point → Point → Set
Slab _≺_ L z = ∃ λ p → ∃ λ q → p ∈ L × q ∈ L × p ≺ q ×
  (p ≺ z ⊎ p ≡ z) × (z ≺ q ⊎ z ≡ q) × 0ℚ ≤ orient p q z

module _ (a : Point) (C : List Point) (m : Point) (D : List Point)
  (oa : AllPairs _<ˡ_ (a ∷ C)) (ca : HE.Convex (a ∷ C))
  (om : AllPairs _>ˡ_ (m ∷ D)) (cm : HE.Convex (m ∷ D))
  (bm : HE.bot a C ≡ m) (ba : HE.bot m D ≡ a) where

  chain-polygon : Polygon
  chain-polygon = record
    { up = HE.edges (a ∷ C) ; lo = HE.edges (m ∷ D)
    ; up-upper = HE.edges-upper (a ∷ C) oa
    ; up-sorted = HE.edges-sorted-up (a ∷ C) oa ca
    ; lo-upper = HE.edges-lower (m ∷ D) om
    ; lo-sorted = HE.edges-sorted-down (m ∷ D) om cm
    ; closed = trans (vecSum≡sumV (HE.edges (a ∷ C) ++ HE.edges (m ∷ D)))
        (trans (sumV-++ (HE.edges (a ∷ C)) (HE.edges (m ∷ D)))
          (trans (cong₂ add (trans (HE.sum-edges a C) (cong (λ q → diff q a) bm))
                            (trans (HE.sum-edges m D) (cong (λ q → diff q m) ba)))
                 (closing a m)))
    }

  private
    start : add a (sumV (HE.edges (a ∷ C))) ≡ m
    start = trans (cong (add a) (trans (HE.sum-edges a C) (cong (λ q → diff q a) bm))) (HE.add-diff a m)

  -- The vertices of the walk from a are the points of both chains.
  walk⊆ : ∀ {x} → x ∈ vertices a (edges chain-polygon) → x ∈ (a ∷ C) ⊎ x ∈ (m ∷ D)
  walk⊆ {x} h with vertices-split a (HE.edges (a ∷ C)) (HE.edges (m ∷ D)) h
  ... | inj₁ h₁ = inj₁ (subst (x ∈_) (HE.vertices-edges a C) h₁)
  ... | inj₂ h₂ = inj₂ (subst (x ∈_) (HE.vertices-edges m D)
                          (subst (λ q → x ∈ vertices q (HE.edges (m ∷ D))) start h₂))

  walk⊇ : ∀ {x} → x ∈ (a ∷ C) ⊎ x ∈ (m ∷ D) → x ∈ vertices a (edges chain-polygon)
  walk⊇ (inj₁ h) = vertices-join₁ a (HE.edges (a ∷ C)) (HE.edges (m ∷ D))
    (subst (_ ∈_) (sym (HE.vertices-edges a C)) h)
  walk⊇ (inj₂ h) = vertices-join₂ a (HE.edges (a ∷ C)) (HE.edges (m ∷ D))
    (subst (λ q → _ ∈ vertices q (HE.edges (m ∷ D))) (sym start)
      (subst (_ ∈_) (sym (HE.vertices-edges m D)) h))

  -- A point on or above both chains lies in the hull of the walk.
  walk-cover : ∀ {z} → z ∈ (a ∷ C) ⊎ Slab _<ˡ_ (a ∷ C) z → z ∈ (m ∷ D) ⊎ Slab _>ˡ_ (m ∷ D) z →
    Conv (∈L (vertices a (edges chain-polygon))) z
  walk-cover (inj₁ r) _ = gen (walk⊇ (inj₁ r))
  walk-cover (inj₂ _) (inj₁ d) = gen (walk⊇ (inj₂ d))
  walk-cover {z} (inj₂ (p , q , pm , qm , pq , pz , zq , f)) (inj₂ (c , d , cm′ , dm , cd , cz , zd , g)) =
    HB.between (∈L (vertices a (edges chain-polygon)))
      (walk⊇ (inj₁ pm)) (walk⊇ (inj₁ qm)) (walk⊇ (inj₂ cm′)) (walk⊇ (inj₂ dm))
      pq pz zq f cd (flip₁ zd) (flip₂ cz) g
    where
    flip₁ : (z >ˡ d ⊎ z ≡ d) → d <ˡ z ⊎ d ≡ z
    flip₁ (inj₁ h) = inj₁ h
    flip₁ (inj₂ e) = inj₂ (sym e)
    flip₂ : (c >ˡ z ⊎ c ≡ z) → z <ˡ c ⊎ z ≡ c
    flip₂ (inj₁ h) = inj₁ h
    flip₂ (inj₂ e) = inj₂ (sym e)

------------------------------------------------------------------------
-- The hull of a strictly increasing list

core : ∀ s₀ ss → AllPairs _<ˡ_ (s₀ ∷ ss) →
  ∃ λ (P : Polygon) →
    (∀ {x} → x ∈ vertices s₀ (edges P) → x ∈ (s₀ ∷ ss)) ×
    (∀ {z} → z ∈ (s₀ ∷ ss) → Conv (∈L (vertices s₀ (edges P))) z)
core s₀ ss ord = P , V⊆S , cover
  where
  m : Point
  m = HE.bot s₀ ss
  rc = RC.build-head s₀ ss
  C = proj₁ rc
  eqR : RC.build (s₀ ∷ ss) ≡ s₀ ∷ C
  eqR = proj₂ rc
  oa : AllPairs _<ˡ_ (s₀ ∷ C)
  oa = subst (AllPairs _<ˡ_) eqR (RC.build-asc (s₀ ∷ ss) ord)
  ca : HE.Convex (s₀ ∷ C)
  ca = subst HE.Convex eqR (RC.build-convex (s₀ ∷ ss))
  bm : HE.bot s₀ C ≡ m
  bm = trans (sym (cong (HE.bot s₀) eqR)) (RC.bot-build s₀ (s₀ ∷ ss))
  re = rev-ends s₀ ss
  rest = proj₁ re
  eqS : reverse (s₀ ∷ ss) ≡ m ∷ rest
  eqS = proj₁ (proj₂ re)
  bt : HE.bot m rest ≡ s₀
  bt = proj₂ (proj₂ re)
  ordD : AllPairs _>ˡ_ (m ∷ rest)
  ordD = subst (AllPairs _>ˡ_) eqS (ap-rev ord)
  dc = DC.build-head m rest
  D = proj₁ dc
  eqD : DC.build (m ∷ rest) ≡ m ∷ D
  eqD = proj₂ dc
  od : AllPairs _>ˡ_ (m ∷ D)
  od = subst (AllPairs _>ˡ_) eqD (DC.build-asc (m ∷ rest) ordD)
  cd : HE.Convex (m ∷ D)
  cd = subst HE.Convex eqD (DC.build-convex (m ∷ rest))
  bd : HE.bot m D ≡ s₀
  bd = trans (trans (sym (cong (HE.bot m) eqD)) (DC.bot-build m (m ∷ rest))) bt
  P : Polygon
  P = chain-polygon s₀ C m D oa ca od cd bm bd

  R⊆S : ∀ {x} → x ∈ (s₀ ∷ C) → x ∈ (s₀ ∷ ss)
  R⊆S {x} m′ = RC.build-∈ (s₀ ∷ ss) (subst (x ∈_) (sym eqR) m′)
  D⊆S : ∀ {x} → x ∈ (m ∷ D) → x ∈ (s₀ ∷ ss)
  -- The steps are stated separately: Agda is very slow at inferring the
  -- lists between them.
  D⊆S {x} h = rev-∈ {x} (s₀ ∷ ss) inS
    where
    inD : x ∈ DC.build (m ∷ rest)
    inD = subst (x ∈_) (sym eqD) h
    inR : x ∈ (m ∷ rest)
    inR = DC.build-∈ (m ∷ rest) inD
    inS : x ∈ reverse (s₀ ∷ ss)
    inS = subst (x ∈_) (sym eqS) inR

  V⊆S : ∀ {x} → x ∈ vertices s₀ (edges P) → x ∈ (s₀ ∷ ss)
  V⊆S h = [ R⊆S , D⊆S ]′ (walk⊆ s₀ C m D oa ca od cd bm bd h)

  cover : ∀ {z} → z ∈ (s₀ ∷ ss) → Conv (∈L (vertices s₀ (edges P))) z
  cover {z} zm = walk-cover s₀ C m D oa ca od cd bm bd
      (RC.above-mem (s₀ ∷ C) z aboveR) (DC.above-mem (m ∷ D) z aboveD)
    where
    aboveR : RC.Above (s₀ ∷ C) z
    aboveR = subst (λ L → RC.Above L z) eqR (RC.build-above (s₀ ∷ ss) ord zm)
    zr : z ∈ (m ∷ rest)
    zr = subst (z ∈_) eqS (∈-rev (s₀ ∷ ss) zm)
    aboveD : DC.Above (m ∷ D) z
    aboveD = subst (λ L → DC.Above L z) eqD (DC.build-above (m ∷ rest) ordD zr)

-- The polygon found for the sorted list S also represents L, if S and L have
-- the same members.
represent : ∀ {L s₀ ss} → (∀ {z} → z ∈ L → z ∈ (s₀ ∷ ss)) → (∀ {z} → z ∈ (s₀ ∷ ss) → z ∈ L) →
  (∃ λ (P : Polygon) →
    (∀ {x} → x ∈ vertices s₀ (edges P) → x ∈ (s₀ ∷ ss)) ×
    (∀ {z} → z ∈ (s₀ ∷ ss) → Conv (∈L (vertices s₀ (edges P))) z)) →
  HullRep L
represent {L} {s₀} {ss} L⊆S S⊆L (P , V⊆S , cover) = record
  { poly = P ; base = s₀
  ; to = λ c → conv-idem (conv-mono (λ zm → cover (L⊆S zm)) c)
  ; from = λ c → conv-mono (λ vm → S⊆L (V⊆S vm)) c
  }

-- The polygon for a sorted list.
sorted-rep : ∀ x L → (∃ λ s₀ → ∃ λ ss → sort (x ∷ L) ≡ s₀ ∷ ss) → HullRep (x ∷ L)
sorted-rep x L (s₀ , ss , eq) = represent S∋ ∈S⇒∈L (core s₀ ss ord)
  where
  ord : AllPairs _<ˡ_ (s₀ ∷ ss)
  ord = subst (AllPairs _<ˡ_) eq (sort-sorted (x ∷ L))
  S∋ : ∀ {z} → z ∈ (x ∷ L) → z ∈ (s₀ ∷ ss)
  S∋ {z} zm = subst (z ∈_) eq (∈-sort (x ∷ L) zm)
  ∈S⇒∈L : ∀ {z} → z ∈ (s₀ ∷ ss) → z ∈ (x ∷ L)
  ∈S⇒∈L {z} zm = sort-∈ (x ∷ L) (subst (z ∈_) (sym eq) zm)

-- Theorem. Every nonempty finite set of points has a polygon with the same hull.
hullPolygon : ∀ x L → HullRep (x ∷ L)
hullPolygon x L = sorted-rep x L (sort-nonempty x L)

-- The vertices of the polygon are points of the list.
sorted-rep-vertices : ∀ x L t {v} →
  v ∈ vertices (HullRep.base (sorted-rep x L t)) (edges (HullRep.poly (sorted-rep x L t))) → v ∈ (x ∷ L)
sorted-rep-vertices x L (s₀ , ss , eq) m =
  sort-∈ (x ∷ L) (subst (_ ∈_) (sym eq) (proj₁ (proj₂ (core s₀ ss (subst (AllPairs _<ˡ_) eq (sort-sorted (x ∷ L))))) m))

hullPolygon-vertices : ∀ x L {v} →
  v ∈ vertices (HullRep.base (hullPolygon x L)) (edges (HullRep.poly (hullPolygon x L))) → v ∈ (x ∷ L)
hullPolygon-vertices x L = sorted-rep-vertices x L (sort-nonempty x L)
