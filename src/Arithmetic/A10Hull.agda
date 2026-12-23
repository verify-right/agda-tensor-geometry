{-# OPTIONS --safe --without-K #-}
-- A.10 for one ε with the hull data constructed from point lists.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- For S = x ∷ xs in the square [c − ρ, c + ρ]², the two RatHulls of
-- Arithmetic.A10Finite.Nest are built by Arithmetic.RatHullOf.ratHull from
-- Arithmetic.HullPolygon: one for S, one for S′ = S ∪ {L, R}.
--
-- Assumption on the points. S is non-collinear. Then S′ ⊇ S is non-collinear
-- (`nc-mono`). A collinear S (one point, or points on one line) has no
-- `RatHull` (the field `noncol` fails); there W_S is the width of a segment
-- and the statement is not covered here.
--
-- Hypotheses of `Nest.In.a10-ε-in` that remain explicit:
--   (a) `Price.compare`: price S′ ≤ price S. This field is false in general
--       (Arithmetic.A10Compare). `Excess′` below replaces it by
--       `ExcessCompare`, W_S + price S′ ≤ W_S′ + price S,
--   (b) `Measured`: K, E and the perimeters of both hulls in the tower,
--   (c) `Price.mono` and `Price.wire`.
module Arithmetic.A10Hull where

open import Arithmetic.A10Compare using (module Over)
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set; module Nest)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.RatHullOf using (ratHull; nc-mono)
open import Data.List.Base using (List; _∷_; _++_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Hulls (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
             (nc : NonCollinear (x ∷ xs)) (inbox : InSquare cx cy ρ (x ∷ xs))
             (ε : ℚ) (0<ε : 0ℚ <ℚ ε) where

  S : List Vec
  S = x ∷ xs

  RS : RatHull S
  RS = ratHull x xs nc

  ncB : NonCollinear (far-set cx cy ρ 0<ρ S ε 0<ε)
  ncB = nc-mono (λ m → ∈-++⁺ˡ m) nc

  RB : RatHull (far-set cx cy ρ 0<ρ S ε 0<ε)
  RB = ratHull x (xs ++ _) ncB

  -- `In T` : a10-ε-in for these hulls; see Arithmetic.A10Finite.Nest.In.
  open Nest cx cy ρ 0<ρ S inbox ε 0<ε RS RB public

  -- A.10 for one ε with `ExcessCompare` (Arithmetic.A10Compare) in place of
  -- `Price.compare`: `Excess′.a10-ε-in′ P A B cmp : W_S ≤ price S + ι ε`.
  module Excess′ = Over cx cy ρ 0<ρ S inbox ε 0<ε RS RB
