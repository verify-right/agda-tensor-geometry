{-# OPTIONS --safe --without-K #-}
-- Computed checks for Arithmetic.ProjectionChain: the unit square, a right
-- triangle, three collinear edges and a segment, each given as a closed
-- angle-sorted edge list over ℚ.
module Arithmetic.ProjectionChainExample where

open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.ProjectionChain
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _<_; _≤_; _+_; _-_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

zero one two minusOne minusTwo : ℚ
zero     = 0ℚ
one      = (+ 1) / 1
two      = (+ 2) / 1
minusOne = (-[1+ 0 ]) / 1
minusTwo = (-[1+ 1 ]) / 1

0<one : 0ℚ < one
0<one = Q.positive⁻¹ one

0<two : 0ℚ < two
0<two = Q.positive⁻¹ two

private
  ge0 : ∀ q → {{_ : Data.Rational.Base.NonNegative q}} → 0ℚ ≤ q
  ge0 q = Q.nonNegative⁻¹ q

-- Unit square: edges (1,0), (0,1) in the upper half-plane and
-- (−1,0), (0,−1) in the lower one.
square : Polygon
square = record
  { up        = (one , zero) ∷ (zero , one) ∷ []
  ; lo        = (minusOne , zero) ∷ (zero , minusOne) ∷ []
  ; up-upper  = inj₂ (refl , 0<one) ∷ inj₁ 0<one ∷ []
  ; up-sorted = (ge0 _ ∷ []) ∷ [] ∷ []
  ; lo-upper  = inj₂ (refl , 0<one) ∷ inj₁ 0<one ∷ []
  ; lo-sorted = (ge0 _ ∷ []) ∷ [] ∷ []
  ; closed    = refl
  }

-- Width of the square in the direction (1,1): the projections of its
-- vertices (0,0), (1,0), (1,1), (0,1), (0,0) are 0, 1, 2, 1, 0.
square-max : maxProj square (one , one) (zero , zero) ≡ two
square-max = refl

square-min : minProj square (one , one) (zero , zero) ≡ zero
square-min = refl

square-identity : (maxProj square (one , one) (zero , zero) - minProj square (one , one) (zero , zero))
                + (maxProj square (one , one) (zero , zero) - minProj square (one , one) (zero , zero))
                ≡ absSum (map (dot (one , one)) (edges square))
square-identity = projection-width-twice square (one , one) (zero , zero)

-- Right triangle with vertices (0,0), (1,0), (0,1): edges (1,0), (−1,1)
-- above the axis and (0,−1) below.
triangle : Polygon
triangle = record
  { up        = (one , zero) ∷ (minusOne , one) ∷ []
  ; lo        = (zero , minusOne) ∷ []
  ; up-upper  = inj₂ (refl , 0<one) ∷ inj₁ 0<one ∷ []
  ; up-sorted = (ge0 _ ∷ []) ∷ [] ∷ []
  ; lo-upper  = inj₁ 0<one ∷ []
  ; lo-sorted = []  ∷ []
  ; closed    = refl
  }

triangle-identity : ∀ u p →
  (maxProj triangle u p - minProj triangle u p) + (maxProj triangle u p - minProj triangle u p)
    ≡ absSum (map (dot u) (edges triangle))
triangle-identity = projection-width-twice triangle

-- Collinear edges: (1,0), (1,0), (−2,0). The polygon is the segment from
-- (0,0) to (2,0) and has no area.
collinear : Polygon
collinear = record
  { up        = (one , zero) ∷ (one , zero) ∷ []
  ; lo        = (minusTwo , zero) ∷ []
  ; up-upper  = inj₂ (refl , 0<one) ∷ inj₂ (refl , 0<one) ∷ []
  ; up-sorted = (ge0 _ ∷ []) ∷ [] ∷ []
  ; lo-upper  = inj₂ (refl , 0<two) ∷ []
  ; lo-sorted = [] ∷ []
  ; closed    = refl
  }

collinear-width : maxProj collinear (one , zero) (zero , zero) - minProj collinear (one , zero) (zero , zero) ≡ two
collinear-width = refl

-- Segment from (0,0) to (1,1) seen from the direction (1,−1): width 0.
diagonal : Polygon
diagonal = segment (one , one) (inj₁ 0<one)

diagonal-width : maxProj diagonal (one , minusOne) (zero , zero) - minProj diagonal (one , minusOne) (zero , zero) ≡ zero
diagonal-width = segment-width (one , one) (inj₁ 0<one) (one , minusOne) (zero , zero)
