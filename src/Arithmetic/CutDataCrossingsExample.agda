{-# OPTIONS --safe --without-K #-}
-- Arithmetic.CutDataCrossings on the unit square with its centre, cut by y = 1/2.
--
-- Sites 0..3 are the corners, site 4 the centre (which lies on the line). Corner 0 is
-- below and corner 2 above the line. The crossings (0,1/2) and (1,1/2) are added by the
-- construction itself, and the cut is abstract: no clip chain is normalised.
module Arithmetic.CutDataCrossingsExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutDataCrossings
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; inside; Nonempty)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; _<_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; _∷_; []; lookup; here; there)
open import Arithmetic.ProjectionChain using (dot)
open import Relation.Nullary.Decidable using (toWitness)

private
  ½ : ℚ
  ½ = (+ 1) / 2

  square : Vec Point 5
  square = (0ℚ , 0ℚ) ∷ (1ℚ , 0ℚ) ∷ (1ℚ , 1ℚ) ∷ (0ℚ , 1ℚ) ∷ (½ , ½) ∷ []

  u : ℚ × ℚ
  u = 0ℚ , 1ℚ

  Z : Subset 5
  Z = inside ∷ inside ∷ inside ∷ inside ∷ inside ∷ []

  a<c : dot u (lookup square zero) < ½
  a<c = toWitness {a? = _ Q.<? _} tt

  c<b : ½ < dot u (lookup square (suc (suc zero)))
  c<b = toWitness {a? = _ Q.<? _} tt

-- CutData for the two closed sides of the square, from the strictness of two corners only.
square-cutData = cutData-of-crossings square u ½ Z (zero , here) {zero} {suc (suc zero)} here (there (there here)) a<c c<b

-- The chord of the cut runs from the first to the second crossing.
square-chord = chord-diff square u ½ Z (zero , here) {zero} {suc (suc zero)} here (there (there here)) a<c c<b
