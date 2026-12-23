{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.A10Trace over ℚ: S = {(0,0), (1,0), (0,1)}, centre (0,0),
-- ρ = 1, ε = 1/10.
--   t = ρ + ρ²/ε = 11, u = t − ρ = 10, u·ε = ρ².
--   The hexagon has vertices (±1,±1), (∓11,0). Its half perimeter is
--   H = 2ρ + 2a with a = √(u² + ρ²) = √101 irrational; the rational upper
--   bound q = u + ε/2 = 10.05 satisfies q² ≥ 101, so H ≤ 2ρ + 2q = 2t + ε.
-- A second instance with rational a: ρ = 3, ε = 9/4, t = 7, a = 5.
module Arithmetic.A10TraceExample where

open import Arithmetic.A10Trace
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_; _/_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

ρ ε q : ℚ
ρ = + 1 / 1
ε = + 1 / 10
q = + 201 / 20

0<ε : 0ℚ < ε
0<ε = toWitness {a? = 0ℚ Q.<? ε} _

-- t = 11.
t-is-11 : farT⁺ ρ ε 0<ε ≡ + 11 / 1
t-is-11 = refl

-- (t − ρ)·ε = ρ².
gap : (farT⁺ ρ ε 0<ε - ρ) * ε ≡ ρ * ρ
gap = farT⁺-gap ρ ε 0<ε

-- q = u + ε/2 encloses a: q² ≥ u² + ρ².
q-encloses : (farT⁺ ρ ε 0<ε - ρ) * (farT⁺ ρ ε 0<ε - ρ) + ρ * ρ ≤ q * q
q-encloses = toWitness {a? = _ Q.≤? _} _

-- Half perimeter bound: 2ρ + 2q = 2t + ε.
half-perimeter : (ρ + ρ) + (q + q) ≡ (farT⁺ ρ ε 0<ε + farT⁺ ρ ε 0<ε) + ε
half-perimeter = refl

-- Rational instance: ρ = 3, ε = 9/4 gives t = 7 and a = 5 (cf. FarPointBoundExample).
t-is-7 : farT⁺ (+ 3 / 1) (+ 9 / 4) (toWitness {a? = 0ℚ Q.<? (+ 9 / 4)} _) ≡ + 7 / 1
t-is-7 = refl
