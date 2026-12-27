{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 in Rad, from the 1-D laws `PriceLaws1D⁺` (cuts with a common point).
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- The hypotheses `Hyps⁺⁺` and both cases of the proof are the instance M = Rad of `A10AllGeneral`.
-- `OpenForSatisfiability` lists the fields not yet known to be satisfiable.
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.A10AllFinal6 (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where

import Arithmetic.A10AllGeneral as General
open import Arithmetic.A10RadFinal using (a10-rad; H-rad)
open import Arithmetic.A10Union using (measured-rad)
open import Arithmetic.A6toA10 using (module Assemble; module Final)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-hasRoots; rad-noinf; rad-total-length)

private
  module A = Assemble Rad Rad-embedding cx cy ρ 0<ρ
  module G = General Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length cx cy ρ 0<ρ x xs

open G public using (Hyps⁺⁺; module Hyps⁺⁺; OpenForSatisfiability; module OpenForSatisfiability)
open G.Proof measured-rad inbox RS RB public using (cmp; flat-cmp-of; col-off-of; col-case-of; col-case)

module _ (H : Hyps⁺⁺) where
  open Hyps⁺⁺ H using (P)

  -- Lemma A.10 in Rad: W_S ≤ price S.
  a10-all⁺⁺ : OrderedDomain._≤_ Rad (Final.width Rad Rad-embedding cx cy ρ 0<ρ x xs inbox RS RB
    (H-rad cx cy ρ 0<ρ x xs inbox RS RB P (cmp H) (col-case H))) (A.Price.price P (x ∷ xs))
  a10-all⁺⁺ = a10-rad cx cy ρ 0<ρ x xs inbox RS RB P (cmp H) (col-case H)
