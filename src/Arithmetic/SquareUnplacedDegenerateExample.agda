{-# OPTIONS --safe --without-K #-}
-- The conclusion of `Arithmetic.SquareUnplacedDegenerate` at the constant price 0 over ℕ:
-- every wire unit at q · q is at most the unit ε = 0, here an equality.
module Arithmetic.SquareUnplacedDegenerateExample where

open import Data.Nat.Base using (ℕ; _≤_; z≤n; _*_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; +-0-commutativeMonoid; +-cancelʳ-≤)
open import Data.Rational.Properties using (+-*-commutativeRing; 1≢0)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareUnplacedDegenerate +-0-commutativeMonoid _≤_ ≤-reflexive ≤-trans
  +-*-commutativeRing 1≢0 using (module Prices)

open Prices (λ _ → 0) (λ _ → z≤n) (λ _ → 0) (λ _ → z≤n) (λ _ → z≤n)
  (λ {a} {b} {d} p → +-cancelʳ-≤ d a b p)

wire-unit : 0 ≤ 0
wire-unit = degenerate 3
