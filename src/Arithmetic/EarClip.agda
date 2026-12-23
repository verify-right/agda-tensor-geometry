{-# OPTIONS --safe --without-K #-}
-- Ear clipping of a strictly convex polygon along the diagonal v₁v₃.
--
-- A list of rational points v₁ v₂ … vₙ is in strictly convex position, in
-- counterclockwise order, when orient vᵢ vⱼ vₖ > 0 for all i < j < k. This is
-- stronger than a left turn at each consecutive triple: a pentagram traversed
-- in star order turns the same way at all five vertices and is not convex.
--
--   `StrictlyConvex`    the definition, closed under deleting vertices
--   `drop₂`             deleting v₂ keeps strict convexity
--   `ear-separates`     for n ≥ 4, v₂ is strictly right of the directed line
--                       v₁v₃ and every later vertex is strictly left of it;
--                       the line meets the vertex set only in v₁ and v₃
--   `Ear`               the split into the triangle v₁v₂v₃ and the polygon
--                       v₁v₃v₄…vₙ, both strictly convex
--
-- Source: the ear-clipping triangulation of convex polygons, e.g. de Berg,
-- Cheong, van Kreveld, Overmars, Computational Geometry: Algorithms and
-- Applications, Section 3.1 (triangulation of polygons).
-- Cuts through two existing vertices create no new crossing sites, so the
-- seam of the cut is the pair {v₁, v₃} of vertices.
module Arithmetic.EarClip where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation using (orient; orient-cyclic; orient-swap)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_; -_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)

-- p is to the left of a→b for every later pair, in list order.
data LeftOf (p : Point) : List Point → Set where
  []  : LeftOf p []
  _∷_ : ∀ {a vs} → All (λ b → 0ℚ < orient p a b) vs → LeftOf p vs → LeftOf p (a ∷ vs)

-- Every increasing triple turns counterclockwise.
data StrictlyConvex : List Point → Set where
  []  : StrictlyConvex []
  _∷_ : ∀ {p vs} → LeftOf p vs → StrictlyConvex vs → StrictlyConvex (p ∷ vs)

private
  leftOf-tail : ∀ {p a vs} → LeftOf p (a ∷ vs) → LeftOf p vs
  leftOf-tail (_ ∷ l) = l

  tail-sc : ∀ {p vs} → StrictlyConvex (p ∷ vs) → StrictlyConvex vs
  tail-sc (_ ∷ s) = s

-- Deleting the second vertex.
drop₂ : ∀ {v₁ v₂ vs} → StrictlyConvex (v₁ ∷ v₂ ∷ vs) → StrictlyConvex (v₁ ∷ vs)
drop₂ (l ∷ s) = leftOf-tail l ∷ tail-sc s

-- Clockwise ⇔ negated counterclockwise.
orient-flip : ∀ p a b → orient p b a ≡ - orient p a b
orient-flip p a b = trans (orient-cyclic p b a)
  (trans (orient-cyclic b a p) (orient-swap p a b))

private
  neg-pos : ∀ {x} → 0ℚ < x → - x < 0ℚ
  neg-pos {x} 0<x = Q.neg-antimono-< 0<x

-- The diagonal v₁v₃ of a convex polygon with at least four vertices.
record Separates (v₁ v₂ v₃ : Point) (rest : List Point) : Set where
  field
    right₂ : orient v₁ v₃ v₂ < 0ℚ
    left₄  : All (λ x → 0ℚ < orient v₁ v₃ x) rest

ear-separates : ∀ {v₁ v₂ v₃ v₄ vs} →
  StrictlyConvex (v₁ ∷ v₂ ∷ v₃ ∷ v₄ ∷ vs) → Separates v₁ v₂ v₃ (v₄ ∷ vs)
ear-separates {v₁} {v₂} {v₃} (((p₁₂₃ ∷ _) ∷ (l₁₃ ∷ _)) ∷ _) = record
  { right₂ = subst (_< 0ℚ) (sym (orient-flip v₁ v₂ v₃)) (neg-pos p₁₂₃)
  ; left₄ = l₁₃ }

-- The ear v₂ and the remaining polygon, both strictly convex.
record Ear (v₁ v₂ v₃ : Point) (rest : List Point) : Set where
  field
    triangle : StrictlyConvex (v₁ ∷ v₂ ∷ v₃ ∷ [])
    others   : StrictlyConvex (v₁ ∷ v₃ ∷ rest)

ear : ∀ {v₁ v₂ v₃ v₄ vs} →
  StrictlyConvex (v₁ ∷ v₂ ∷ v₃ ∷ v₄ ∷ vs) → Ear v₁ v₂ v₃ (v₄ ∷ vs)
ear {v₁} {v₂} {v₃} {v₄} {vs} s@(((p ∷ _) ∷ _) ∷ _) = record
  { triangle = ((p ∷ []) ∷ ([] ∷ [])) ∷ (([] ∷ []) ∷ ([] ∷ []))
  ; others = drop₂ s }

------------------------------------------------------------------------
-- Decision procedure.

open import Data.List.Relation.Unary.All.Properties using ()
open import Data.List.Relation.Unary.All using (all?)
open import Data.Product.Base using (uncurry)
open import Relation.Nullary.Decidable using (Dec; yes; no; map′; _×?_)

leftOf? : ∀ p vs → Dec (LeftOf p vs)
leftOf? p [] = yes []
leftOf? p (a ∷ vs) = map′ (uncurry _∷_) (λ { (x ∷ l) → x , l })
  (all? (λ b → 0ℚ Q.<? orient p a b) vs ×? leftOf? p vs)

strictlyConvex? : ∀ vs → Dec (StrictlyConvex vs)
strictlyConvex? [] = yes []
strictlyConvex? (p ∷ vs) = map′ (uncurry _∷_) (λ { (l ∷ s) → l , s })
  (leftOf? p vs ×? strictlyConvex? vs)
