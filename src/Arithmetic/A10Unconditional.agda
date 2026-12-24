{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 in Rad, with no hypotheses beyond the hull data RS, RB:
-- the width of the hull polygon is at most the price of S.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `A10HypsWL.Hyps⁺⁺-wL` reduces the hypotheses `A10AllFinal6.Hyps⁺⁺` to `OpenFacts`;
-- `OpenFactsRad.openFacts-Rad` proves `OpenFacts`; `A10AllFinal6.a10-all⁺⁺` concludes.
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.A10Unconditional (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where

import Arithmetic.A10AllFinal6 as F6
import Arithmetic.A10HypsWL as HWL
import Arithmetic.OpenFactsRad as OFR
open import Arithmetic.A10RadFinal using (H-rad)
open import Arithmetic.A6toA10 using (module Assemble; module Final)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)

private
  module RD = OrderedDomain Rad
  module A = Assemble Rad Rad-embedding cx cy ρ 0<ρ
  module F = F6 cx cy ρ 0<ρ x xs inbox RS RB
  module W = HWL cx cy ρ 0<ρ x xs inbox RS RB

-- The statement for arbitrary hypotheses. Naming it once keeps Agda from unfolding `H` below.
Statement : F.Hyps⁺⁺ → Set
Statement H = RD._≤_ (Final.width Rad Rad-embedding cx cy ρ 0<ρ x xs inbox RS RB
            (H-rad cx cy ρ 0<ρ x xs inbox RS RB (F.Hyps⁺⁺.P H) (F.cmp H) (F.col-case H)))
         (A.Price.price (F.Hyps⁺⁺.P H) (x ∷ xs))

conclude : ∀ H → Statement H
conclude H = F.a10-all⁺⁺ H

H-wL : F.Hyps⁺⁺
H-wL = W.Hyps⁺⁺-wL (OFR.openFacts-Rad cx cy ρ 0<ρ x xs)

-- Unconditional Lemma A.10 at Rad: `width ≤ price P S`.
a10-unconditional : Statement H-wL
a10-unconditional = conclude H-wL
