{-# OPTIONS --safe --without-K #-}
-- Arithmetic.RankDecayRatio.decay-ratio with decay factor 1/2: from
-- 2^k · ρ ≤ 1^k · R and k ≥ 3 · 1 the ratio ρ / R is at most 1 / 3.
-- At k = 3, ρ = 1, R = 8: 8 · 1 ≤ 1 · 8, and 3 · 1 ≤ 1 · 8.
module Arithmetic.RankDecayRatioExample where

open import Data.Nat.Base using (ℕ; _*_; _^_; _≤_; z≤n; s≤s)
open import Arithmetic.RankDecayRatio using (decay-ratio)

check : 3 * 1 ≤ 1 * 8
check = decay-ratio 3 1 1 2 3 1 8 (s≤s z≤n) (s≤s (s≤s z≤n)) (s≤s z≤n)
  (s≤s (s≤s (s≤s z≤n))) (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
