{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 in Rad for any price that dominates the width price wL on S.
--
-- `A10Unconditional.a10-unconditional` proves  width ≤ price P S  for the price δ = wL (half the
-- perimeter of the hull polygon). Lemma A.10 is monotone in the price: if wL S ≤ δ S, then
-- width ≤ δ S. A price δ (for example the evaluated Crofton price of S) therefore satisfies A.10
-- at S as soon as it dominates wL at S. Domination is the only relation between δ and wL used. None of
-- the fields of `A10AllFinal6.Hyps⁺⁺` (hull-inv, point, grows, sub, HypU, laws1D, pair-wire) has to be
-- proved for δ; they are discharged for wL by `A10Unconditional`.
--
-- Whether a given δ dominates wL is the content of the comparison of δ with the mean width
-- (Theorem 3.4 of the source). It is not proved here.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.A10PriceDomination (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where

import Arithmetic.A10AllFinal6 as F6
import Arithmetic.A10Unconditional as U
open import Arithmetic.A10RadFinal using (H-rad)
open import Arithmetic.A6toA10 using (module Assemble; module Final)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)

private
  module RD = OrderedDomain Rad
  module RL = Lemmas Rad
  module A = Assemble Rad Rad-embedding cx cy ρ 0<ρ
  module F = F6 cx cy ρ 0<ρ x xs inbox RS RB
  module C = U cx cy ρ 0<ρ x xs inbox RS RB

-- The width price wL of S, as the price of the assembled `Price` of `H-wL`.
wL-price : RD.Carrier
wL-price = A.Price.price (F.Hyps⁺⁺.P C.H-wL) (x ∷ xs)

width-wL : RD.Carrier
width-wL = Final.width Rad Rad-embedding cx cy ρ 0<ρ x xs inbox RS RB
  (H-rad cx cy ρ 0<ρ x xs inbox RS RB (F.Hyps⁺⁺.P C.H-wL) (F.cmp C.H-wL) (F.col-case C.H-wL))

a10-wL : RD._≤_ width-wL wL-price
a10-wL = C.a10-unconditional

-- A.10 for a dominating price δ: width ≤ wL S ≤ δ S.
a10-dominated : ∀ (δ : List Vec → RD.Carrier) → RD._≤_ wL-price (δ (x ∷ xs)) →
  RD._≤_ width-wL (δ (x ∷ xs))
a10-dominated δ dom = RL.≤-trans {width-wL} {wL-price} {δ (x ∷ xs)} a10-wL dom
