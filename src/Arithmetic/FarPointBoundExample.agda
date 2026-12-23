{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.FarPointSqrt and Arithmetic.FarPointBound over ℚ.
-- ρ = 3, t = 7: u = t − ρ = 4 and (4,3) has length 5. The hexagon half
-- perimeter is 2ρ + 2·5 = 16 = 2t + 2, and the bound is ρ²/(t−ρ) = 9/4
-- (2ρ²/t = 18/7 since t ≥ 2ρ).
module Arithmetic.FarPointBoundExample where

open import Arithmetic.FarPointBound
open import Arithmetic.FarPointSqrt using (module Domain)
open import Arithmetic.OrderedDomainLength using (module Lengths)
open import Arithmetic.RadicalTowerOrder using (Level; base)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; _≤_; _<_; -_; _/_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

private
  K = Level.K base
  E = Level.embedding base
  open Lengths K E using (IsLenK; mkLen)

ρ t b c a : ℚ
ρ = + 3 / 1
t = + 7 / 1
b = + 9 / 4
c = + 18 / 7
a = + 5 / 1

-- (4,3) has length 5.
len-4-3 : IsLenK (t - ρ , ρ) a
len-4-3 = mkLen (toWitness {a? = (+ 0 / 1) Q.≤? a} _) refl

-- u b = ρ² and t c = 2ρ².
ub : (t - ρ) * b ≡ ρ * ρ
ub = refl

tc : t * c ≡ ρ * ρ + ρ * ρ
tc = refl

-- W = 16, Δ = T = 14: the excess 2 is at most 9/4, and at most 18/7.
excess≤b : (+ 16 / 1) + - (+ 14 / 1) ≤ b
excess≤b = far-point-excess K E ρ t b {a} {+ 16 / 1} {+ 14 / 1} {+ 14 / 1}
  (toWitness {a? = (+ 0 / 1) Q.<? ρ} _) (toWitness {a? = ρ Q.<? t} _) ub len-4-3
  (toWitness {a? = (+ 16 / 1) Q.≤? ((ρ + ρ) + (a + a))} _) refl (Q.≤-refl)

excess≤c : (+ 16 / 1) + - (+ 14 / 1) ≤ c
excess≤c = far-point-excess-2/t K E ρ t b c {a} {+ 16 / 1} {+ 14 / 1} {+ 14 / 1}
  (toWitness {a? = (+ 0 / 1) Q.<? ρ} _) (toWitness {a? = ρ Q.<? t} _)
  (toWitness {a? = (ρ + ρ) Q.≤? t} _) ub tc len-4-3
  (toWitness {a? = (+ 16 / 1) Q.≤? ((ρ + ρ) + (a + a))} _) refl (Q.≤-refl)

-- G6 on (u, r, a) = (3, 4, 5): 2·3·5 ≤ 2·9 + 16.
newton-3-4-5 : ((+ 3 / 1) + (+ 3 / 1)) * a ≤ ((+ 3 / 1) + (+ 3 / 1)) * (+ 3 / 1) + (+ 4 / 1) * (+ 4 / 1)
newton-3-4-5 = Domain.newton-domain K (+ 3 / 1) (+ 4 / 1) a refl
