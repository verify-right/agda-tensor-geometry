{-# OPTIONS --safe --without-K #-}
-- Convex polygons as a body algebra for the width characterisation (R27).
--
-- Bodies are polygons (Arithmetic.ProjectionChain.Polygon). Given a total
-- length function ℓ : Point → G with IsLen e (ℓ e), the perimeter of a
-- polygon is the sum of the lengths of its edges and W = (1/2) ⊙ perimeter.
--
--   ⊕ = _⊞_            Minkowski sum by edge merge     (PolygonSum)
--   ⊖ = negP           point reflection: edges negated, halves swapped
--   pt = nullP         the one-point polygon (no edges)
--   seg e              the segment [0,e] (nullP when e = 0)
--   ≈                  the edge lists are permutations of each other
--
-- All hypotheses of Arithmetic.WidthCharSetoid.BodySetoid are proved:
-- Minkowski additivity of W, reflection invariance, W(pt) = 0, W(seg e) = ℓ e
-- and representation independence of W under ≈. The zonogon identity
-- P ⊞ ⊖P ≈ Z (edges P) holds at the level of edge lists (`zonogon-edges`).
-- The hull-level statement is PlanarSeparationInstance.zonogon-identity;
-- that the vertex hull of A ⊞ B is conv A + conv B is not proved here.
module Arithmetic.PolygonBody where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum; halve)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonMerge using (vplus; vplus-comm; vplus-assoc; vplus-zeroˡ)
open import Arithmetic.PolygonPerimeter using (Per; per-unique; per-++; module Width)
open import Arithmetic.PolygonSum
open import Arithmetic.ProjectionChain
open import Arithmetic.WidthCharSetoid using (BodySetoid)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (map-++; ++-assoc)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans; ↭-reflexive; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺ˡ; ++⁺ʳ; ++-comm; shift)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (map⁺)
import Data.List.Relation.Unary.AllPairs as AP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as APP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; -_; _<_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_on_)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)

------------------------------------------------------------------------
-- Polygons: point, reflection, segments

nullP : Polygon
nullP = record { up = []; lo = []; up-upper = []; up-sorted = []; lo-upper = []; lo-sorted = []; closed = refl }

private
  neg-neg-vec : ∀ e → neg (neg e) ≡ e
  neg-neg-vec (a , b) = cong₂ _,_ (neg-inv a) (neg-inv b)
    where
    neg-inv : ∀ p → - (- p) ≡ p
    neg-inv = solve-∀

  vneg : Vec → Vec
  vneg = neg

  sum-neg : ∀ xs → vecSum (map neg xs) ≡ neg (vecSum xs)
  sum-neg [] = refl
  sum-neg (x ∷ xs) = ≡-trans (cong (vplus (neg x)) (sum-neg xs)) (lem x (vecSum xs))
    where
    lem : ∀ u v → vplus (neg u) (neg v) ≡ neg (vplus u v)
    lem (a , b) (c , d) = cong₂ _,_ (l a c) (l b d)
      where
      l : ∀ a c → - a + - c ≡ - (a + c)
      l = solve-∀

  neg-zero-sum : ∀ u l → vplus u l ≡ (0ℚ , 0ℚ) → vplus (neg l) (neg u) ≡ (0ℚ , 0ℚ)
  neg-zero-sum u l h = ≡-trans (lem u l) (cong neg h)
    where
    lem : ∀ u l → vplus (neg l) (neg u) ≡ neg (vplus u l)
    lem (a , b) (c , d) = cong₂ _,_ (m a c) (m b d)
      where
      m : ∀ a c → - c + - a ≡ - (a + c)
      m = solve-∀

negP : Polygon → Polygon
negP P = record
  { up        = map neg (lo P)
  ; lo        = map neg (up P)
  ; up-upper  = map⁺ (lo-upper P)
  ; up-sorted = APP.map⁺ (AP.map (λ {x} {y} s → subst (0ℚ ≤_) (sym (cross-neg x y)) s) (lo-sorted P))
  ; lo-upper  = map⁺ (All.map (λ {e} u → subst Upper (sym (neg-neg-vec e)) u) (up-upper P))
  ; lo-sorted = APP.map⁺ (AP.map (λ {x} {y} s → subst (0ℚ ≤_) (sym (cross-neg x y)) s) (up-sorted P))
  ; closed    = ≡-trans (vecSum-++ (map neg (lo P)) (map neg (up P)))
      (≡-trans (cong₂ vplus (sum-neg (lo P)) (sum-neg (up P)))
      (neg-zero-sum (vecSum (up P)) (vecSum (lo P)) (≡-trans (sym (vecSum-++ (up P) (lo P))) (closed P))))
  }

edges-nullP : edges nullP ≡ []
edges-nullP = refl

edges-negP : ∀ P → edges (negP P) ↭ map neg (edges P)
edges-negP P = trans (++-comm (map neg (lo P)) (map neg (up P)))
                     (↭-reflexive (sym (map-++ neg (up P) (lo P))))

-- Every vector is in the upper half-plane, in the lower one, or zero.
classify : ∀ e → Upper e ⊎ Upper (neg e) ⊎ e ≡ (0ℚ , 0ℚ)
classify (a , b) with Q.<-cmp b 0ℚ
... | tri> _ _ 0<b = inj₁ (inj₁ 0<b)
... | tri< b<0 _ _ = inj₂ (inj₁ (inj₁ (Q.neg-antimono-< b<0)))
... | tri≈ _ b0 _ with Q.<-cmp a 0ℚ
...   | tri> _ _ 0<a = inj₁ (inj₂ (b0 , 0<a))
...   | tri< a<0 _ _ = inj₂ (inj₁ (inj₂ (cong -_ b0 , Q.neg-antimono-< a<0)))
...   | tri≈ _ a0 _ = inj₂ (inj₂ (cong₂ _,_ a0 b0))

-- The segment [0,e].
seg : Vec → Polygon
seg e with classify e
... | inj₁ ue = segment e ue
... | inj₂ (inj₁ un) = segment (neg e) un
... | inj₂ (inj₂ _) = nullP

-- Edges of Upper vectors are nonzero.
upper-nz : ∀ {e} → Upper e → e ≡ (0ℚ , 0ℚ) → ⊥
upper-nz {a , b} (inj₁ 0<b) h = Q.<-irrefl (sym (cong proj₂ h)) 0<b
upper-nz {a , b} (inj₂ (_ , 0<a)) h = Q.<-irrefl (sym (cong proj₁ h)) 0<a

edges-seg : ∀ e → (e ≡ (0ℚ , 0ℚ) → ⊥) → edges (seg e) ↭ e ∷ neg e ∷ []
edges-seg e nz with classify e
... | inj₁ ue = refl
... | inj₂ (inj₁ un) = trans (swap (neg e) (neg (neg e)) refl) (↭-reflexive (cong (λ t → t ∷ neg e ∷ []) (neg-neg-vec e)))
... | inj₂ (inj₂ z) = ⊥-elim (nz z)

-- Zonogon of an edge list.
Z : List Vec → Polygon
Z []       = nullP
Z (e ∷ es) = seg e ⊞ Z es

pairs : List Vec → List Vec
pairs []       = []
pairs (e ∷ es) = e ∷ neg e ∷ pairs es

NonZero : List Vec → Set
NonZero = All (λ e → e ≡ (0ℚ , 0ℚ) → ⊥)

edges-Z : ∀ {es} → NonZero es → edges (Z es) ↭ pairs es
edges-Z [] = refl
edges-Z {e ∷ es} (nz ∷ r) = trans (edges-⊞ (seg e) (Z es))
  (trans (++⁺ʳ (edges (Z es)) (edges-seg e nz)) (prep e (prep (neg e) (edges-Z r))))

pairs-split : ∀ es → pairs es ↭ es ++ map neg es
pairs-split [] = refl
pairs-split (e ∷ es) = prep e (trans (prep (neg e) (pairs-split es)) (↭-sym (shift (neg e) es (map neg es))))

-- Edges of a polygon are nonzero.
edges-nz : ∀ P → NonZero (edges P)
edges-nz P = ++nz (All.map upper-nz (up-upper P)) (All.map (λ {e} u h → upper-nz u (≡-trans (cong neg h) refl)) (lo-upper P))
  where
  ++nz : ∀ {xs ys} → NonZero xs → NonZero ys → NonZero (xs ++ ys)
  ++nz [] r = r
  ++nz (h ∷ l) r = h ∷ ++nz l r

-- The zonogon identity on edge lists: edges (P ⊞ ⊖P) ↭ edges (Z (edges P)).
zonogon-edges : ∀ P → edges (P ⊞ negP P) ↭ edges (Z (edges P))
zonogon-edges P = trans (edges-⊞ P (negP P))
  (trans (++⁺ˡ (edges P) (edges-negP P))
    (↭-sym (trans (edges-Z (edges-nz P)) (pairs-split (edges P)))))
