{-# OPTIONS --safe --without-K #-}
-- Arithmetic.CutDataOf on the unit square with its centre, cut by the horizontal
-- line through the centre.
--
-- Sites 0..4 are the corners and the centre, sites 5, 6 the crossings (0,1/2) and
-- (1,1/2) of the line y = 1/2 with the sides (SignLinkCut.addCrossings). The cut
-- exists (`cut-exists`) because corner 0 lies below and corner 2 above the line.
-- Only the boundary is checked: the cut is abstract and no clip chain is normalised.
-- The seam hypothesis (the crossing points of the cut lie in the hull of the
-- sites on the line) and the chord equation are left as parameters.
module Arithmetic.CutDataOfExample where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipHull using (x₁; x₂)
open import Arithmetic.ClipPerimeter using (run)
import Arithmetic.ClipSideHulls as SH
open import Arithmetic.CutData {7} using (CutData)
open import Arithmetic.CutDataOf {7}
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (closedSide⁺; closedSide⁻; meet)
open import Arithmetic.CutSeamSites using (signOf)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (dot)
open import Arithmetic.SeamCrossings using (form)
open import Arithmetic.SignLinkCut using (signLink; addCrossings; crossingMask)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; inside; outside; _∪_; _∈_; Nonempty)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; _∷_; []; lookup; map; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

private
  ½ : ℚ
  ½ = (+ 1) / 2

  square : Vec Point 5
  square = (0ℚ , 0ℚ) ∷ (1ℚ , 0ℚ) ∷ (1ℚ , 1ℚ) ∷ (0ℚ , 1ℚ) ∷ (½ , ½) ∷ []

  u : ℚ × ℚ
  u = 0ℚ , 1ℚ

  pts : Vec Point 7
  pts = addCrossings square u ½ (0ℚ , ½) (1ℚ , ½) refl refl

  P : Fin 7 → Point
  P = lookup pts

  SL = signLink pts u ½

  Z : Subset 7
  Z = inside ∷ inside ∷ inside ∷ inside ∷ inside ∷ outside ∷ outside ∷ []

  C : Subset 7
  C = crossingMask square u ½ (0ℚ , ½) (1ℚ , ½) refl refl

  ne : Nonempty Z
  ne = zero , here

  ss = map (signOf (form u ½)) pts

  a<c : dot u (P zero) < ½
  a<c = toWitness {a? = _ Q.<? _} tt

  c<b : ½ < dot u (P (suc (suc zero)))
  c<b = toWitness {a? = _ Q.<? _} tt

  ma : zero ∈ (Z ∪ C)
  ma = x∈p∪q⁺ {p = Z} {q = C} (inj₁ here)

  mb : suc (suc zero) ∈ (Z ∪ C)
  mb = x∈p∪q⁺ {p = Z} {q = C} (inj₁ (there (there here)))

-- The cut of the sorted rotation of the polygon of Z ∪ C.
X₀ = cut-exists P u ½ ss SL Z C ne ma mb a<c c<b

-- CutData for the two closed sides, given the seam hypothesis and the chord equation.
square-cutData : SH.SeamSites P u ½ ss SL Z C (x₁ X₀) (x₂ X₀) → ∀ {chord} → sumV (run X₀) ≡ chord →
  CutData P (closedSide⁺ ss Z C) (closedSide⁻ ss Z C) (Z ∪ C) (meet ss Z C) chord
square-cutData MS ch = cutData-of P u ½ ss SL Z C ne X₀ MS ch
