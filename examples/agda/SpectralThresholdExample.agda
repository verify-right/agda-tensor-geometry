{-# OPTIONS --safe --without-K #-}
-- t = u = 1, ρ = 1.40, rational lower approximation d = a − ρ = 0.01421356
-- (a = 1.41421356 ≤ √2). Checks that n = 9900 exceeds (t+u)/d², i.e.
-- t+u < n·d·d. Conditional on the abstract Price hypotheses; see
-- Arithmetic.SpectralThreshold. Small checks by decision, no records.
module SpectralThresholdExample where

open import Data.Rational.Base using (ℚ; _*_; _<_; _/_; 0ℚ)
open import Data.Rational.Properties using (_<?_)
open import Data.Integer using (+_)
open import Data.Nat using (ℕ)
open import Relation.Nullary.Decidable using (True; toWitness)

d : ℚ
d = + 1421356 / 100000000

two : ℚ
two = + 2 / 1

n : ℚ
n = + 9900 / 1

-- 9900 suffices.
n-suffices : two < n * (d * d)
n-suffices = toWitness {a? = two <? n * (d * d)} _

-- 9899 does not (2/d² = 9899.7…).
n′ : ℚ
n′ = + 9899 / 1

n′-fails : True (n′ * (d * d) <? two)
n′-fails = _
