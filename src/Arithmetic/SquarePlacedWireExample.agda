{-# OPTIONS --safe --without-K #-}
-- Wire values at the constant price 0 over ℕ: unit = 0, W q = 4 · 0 = 0.  The example tests the
-- arithmetic of `Arithmetic.SquarePlacedWire` (split, grouping, monotonicity); the constant price is
-- not a model of the wire law with nonzero unit.
module Arithmetic.SquarePlacedWireExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s; _+_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; ≤-antisym; +-mono-≤; +-0-commutativeMonoid)
open import Data.Rational.Properties using (+-*-commutativeRing; 1≢0)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.LinearOverheadExample using (counts; charge; groups)
open import Arithmetic.SquareStarOrder (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (Site)
open Site
open import Arithmetic.SquarePlacedWire +-0-commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤
  +-*-commutativeRing 1≢0 ≤-antisym using (module Prices)

y4 : Fin 4 → Site
y4 _ = a

open Prices counts charge groups z≤n (λ _ _ → 0) y4 O (λ _ → 0)
  (λ _ _ _ _ → z≤n) (λ _ _ _ → z≤n) (λ _ → z≤n)

-- W 5 = 4 · unit 5 = 0 and the product bound W 2 + W 3 ≤ W 6.
wire-value : W 5 ≡ 0
wire-value = refl

product-bound : W 2 + W 3 ≤ W 6
product-bound = split 2 3 (s≤s z≤n) (s≤s z≤n)
