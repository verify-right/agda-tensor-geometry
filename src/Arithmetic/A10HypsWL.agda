{-# OPTIONS --safe --without-K #-}
-- The hypothesis list `A10AllFinal6.Hyps⁺⁺` for δL = wL, the width of the hull polygon,
-- modulo `OpenFacts`.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `Hyps⁺⁺-wL : OpenFacts → Hyps⁺⁺`. Proved from `AddPoint` and `Sub`:
--   listPrice     WListPrice.wList-ListPrice
--   P, price-eq   WidthPrice.price-wL (mono-wL, wire-wL)
--   laws1D        A10LawsWL.laws-wL (ListPriceCutSub.cut-sub, WidthFlat.flat-wL)
--   pair-wire     WidthWire.wire-wL (eL = 0)
--   Hy            WidthHyp.hyp-wL: leaf WidthPriceHyps.leaf, edges EdgeCutCrossingEdge.crossing-edge
-- Open (`OpenFacts`, a Σ-type): AddPoint, Sub, `PricesT` (EuclideanPriceLaws W for all W)
-- and `ConverseT` (PriceConverseLaws W for all W).
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.A10HypsWL (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where

import Arithmetic.A10AllFinal6
import Arithmetic.A10HypsWLGeneral
import Arithmetic.WidthColOff
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length; rad-noinf; rad-hasRoots)

private
  module F6 = Arithmetic.A10AllFinal6 cx cy ρ 0<ρ x xs inbox RS RB
  module WCO = Arithmetic.WidthColOff Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length cx cy ρ 0<ρ x xs
  module GH = Arithmetic.A10HypsWLGeneral Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length cx cy ρ 0<ρ x xs

-- The two records have the same fields. H is a variable, so no price is unfolded here.
from-general : GH.Hyps → F6.Hyps⁺⁺
from-general H = record { GH.Hyps H }

OpenFacts : Set
OpenFacts = WCO.OpenFacts

Hyps⁺⁺-wL : OpenFacts → F6.Hyps⁺⁺
Hyps⁺⁺-wL O = from-general (GH.hyps-wL O)
