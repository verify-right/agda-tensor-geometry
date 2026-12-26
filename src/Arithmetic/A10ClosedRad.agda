{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 at Rad for every non-collinear nonempty site list in a square, closed form.
--
-- `A10Unconditional.a10-unconditional` takes the hull data `RS` (of S) and `RB` (of S ∪ {L, R},
-- `A10Finite.far-set`). `RatHullOf.ratHull` constructs a RatHull of every non-collinear
-- nonempty list, and `RatHullOf.nc-mono` carries non-collinearity from S to the larger list.
-- The conclusion is `width ≤ price P S` of `A10Unconditional`, with the price δ = wL (width of the
-- hull polygon); it is not Lemma A.10 for the Crofton or rank price.
-- Eto, Lemma A.10: https://hexagonmath.org/pdf/2612.04265v1#page=45
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_; _++_)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
module Arithmetic.A10ClosedRad (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs)) where

import Arithmetic.A10Unconditional as U
open import Arithmetic.RatHullOf using (ratHull; nc-mono)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Base using ([])
open import Data.Product.Base using (_,_)

private
 abstract
  -- A non-collinear list is nonempty.
  rh : ∀ Z → NonCollinear Z → RatHull Z
  rh [] (p , q , r , () , _)
  rh (z ∷ Z) nc = ratHull z Z nc

  RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs)
  RS nc = ratHull x xs nc

  RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)
  RB nc ε 0<ε = rh (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε) (nc-mono (λ {z} m → ∈-++⁺ˡ {xs = x ∷ xs} m) nc)

private
 module Closed = U cx cy ρ 0<ρ x xs inbox RS RB

-- Width of the hull polygon ≤ price of the sites (price δ = wL), at Rad.
-- The statement is `A10Unconditional.Statement` at `H-wL`, named to avoid unfolding it.
a10-closed : U.Statement cx cy ρ 0<ρ x xs inbox RS RB (U.H-wL cx cy ρ 0<ρ x xs inbox RS RB)
a10-closed = U.a10-unconditional cx cy ρ 0<ρ x xs inbox RS RB
