{-# OPTIONS --safe --without-K #-}
-- Arithmetic.EnergyRankDecay on numbers: r = 4, A / B = 3 / 2 < 4, k = 1.
-- A rank ρ = 2 satisfies ρ · B^2 = 8 ≤ 9 = A^2, and the decay form is
-- (B r)^1 · ρ = 16 ≤ 3 · 16 = A^1 · r^2. The ratio ρ / R = 2 / 16 is at most
-- a / b = 3 / 8.
module Arithmetic.EnergyRankDecayExample where

open import Data.Nat.Base using (ℕ; _*_; _^_; _≤_; z≤n; s≤s)
open import Arithmetic.EnergyRankDecay using (energy-decay; energy-decay-pred)

bound : 2 * 2 ^ 2 ≤ 3 ^ 2
bound = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))

decay : (2 * 4) ^ 2 * 2 ≤ 3 ^ 2 * 4 ^ 2
decay = energy-decay 3 2 4 2 2 bound

-- (B r)^1 · ρ = 16 ≤ 48 = A^1 · r^2.
decay-pred : (2 * 4) ^ 1 * 2 ≤ 3 ^ 1 * 4 ^ 2
decay-pred = energy-decay-pred 3 2 4 1 2 (s≤s z≤n) (s≤s z≤n) (s≤s (s≤s (s≤s z≤n))) bound
