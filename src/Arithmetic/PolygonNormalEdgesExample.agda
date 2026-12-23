{-# OPTIONS --safe --without-K #-}
-- The unit square and the unit square with its bottom edge split into two
-- halves have different edge lists and the same normal form (2,0), (0,2)
-- (each upper edge and its reflected lower edge are added). The sorted lists
-- `symEdges` are written out, since the angular merge is a rational comparison.
module Arithmetic.PolygonNormalEdgesExample where

open import Arithmetic.PolygonNormalEdges
open import Arithmetic.ParallelMerge using (mergeAdj)
open import Arithmetic.ProjectionChain
open import Arithmetic.ProjectionChainExample using (square; zero; one; two; minusOne; 0<one)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_; _<_; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

half : ℚ
half = (+ 1) / 2

0<half : zero < half
0<half = Q.positive⁻¹ half

private
  ge0 : ∀ q → {{_ : Data.Rational.Base.NonNegative q}} → zero ≤ q
  ge0 q = Q.nonNegative⁻¹ q

-- The bottom edge (1,0) split into (½,0), (½,0).
squareSplit : Polygon
squareSplit = record
  { up        = (half , zero) ∷ (half , zero) ∷ (zero , one) ∷ []
  ; lo        = (minusOne , zero) ∷ (zero , minusOne) ∷ []
  ; up-upper  = inj₂ (refl , 0<half) ∷ inj₂ (refl , 0<half) ∷ inj₁ 0<one ∷ []
  ; up-sorted = (ge0 _ ∷ ge0 _ ∷ []) ∷ (ge0 _ ∷ []) ∷ [] ∷ []
  ; lo-upper  = inj₂ (refl , 0<one) ∷ inj₁ 0<one ∷ []
  ; lo-sorted = (ge0 _ ∷ []) ∷ [] ∷ []
  ; closed    = refl
  }

-- The sorted merge of up ++ reflected lo for the two polygons, written out.
symSquare symSplit : List Vec
symSquare = (one , zero) ∷ (one , zero) ∷ (zero , one) ∷ (zero , one) ∷ []
symSplit  = (half , zero) ∷ (half , zero) ∷ (one , zero) ∷ (zero , one) ∷ (zero , one) ∷ []

normal-square : mergeAdj symSquare ≡ (two , zero) ∷ (zero , two) ∷ []
normal-square = refl

same-normal-form : mergeAdj symSplit ≡ mergeAdj symSquare
same-normal-form = refl
