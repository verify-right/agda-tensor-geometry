{-# OPTIONS --safe --without-K #-}
-- Numeric instances of the CRTLoss threshold and absorption lemmas.
module Arithmetic.CRTLossExample where

open import Data.Nat.Base using (ℕ; _^_; _≤_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Arithmetic.CRTLoss using (prime-count-threshold; absorb; absorb-rational)

-- Natural gap g = 1. With prime count P = 4 and m = P = 4, P ≤ 2^(m·g).
natural-threshold : 4 ≤ 2 ^ (4 *ₙ 1)
natural-threshold = prime-count-threshold 4 1 4 NP.≤-refl

-- P · 2^(m·c) ≤ 2^(m·(g+c)) for P = 4, g = 1, c = 2, m = 4:
-- 4 · 2^8 = 1024 ≤ 2^12 = 4096.
natural-absorb : 4 *ₙ 2 ^ (4 *ₙ 2) ≤ 2 ^ (4 *ₙ (1 +ₙ 2))
natural-absorb = absorb 4 2 1 4 NP.≤-refl

-- Rational gap g = a / b = 1 / 2. With P = 2, m = P^b = 4,
-- (P · 2^(m·c))^b ≤ 2^(m·(a + b·c)) for c = 1:
-- (2 · 16)^2 = 1024 ≤ 2^12 = 4096.
rational-absorb : (2 *ₙ 2 ^ (4 *ₙ 1)) ^ 2 ≤ 2 ^ (4 *ₙ (1 +ₙ 2 *ₙ 1))
rational-absorb = absorb-rational 2 1 1 2 4 NP.≤-refl
