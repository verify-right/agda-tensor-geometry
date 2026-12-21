{-# OPTIONS --safe --without-K #-}
-- Two bounds of 1 add to a bound of 2.
module Arithmetic.AdditiveSumBoundExample where

open import Data.List.Base using ([])
open import Data.Nat.Base using (_+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using
  (+-*-commutativeSemiring; ≤-reflexive; ≤-trans; ≤-antisym; +-mono-≤)
import Arithmetic.AdditiveSumBound
  +-*-commutativeSemiring +-*-commutativeSemiring
  _≤_ ≤-reflexive ≤-trans ≤-antisym +-mono-≤ as Bound
open Bound using (same)

empty = same []

added : (1 + 1) ≤ (2 + 2)
added = s≤s (s≤s z≤n)
