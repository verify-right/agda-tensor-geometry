{-# OPTIONS --safe --without-K #-}
-- The comparison of RankLossThreshold at D = 2, h = 1, a = 2, b = 3, k = 4.
-- Once 3^4 · ρ ≤ 2^4 · R with ρ = 1 and R = 3^4, the threshold gives 2 · ρ ≤ 1 · R.
module Arithmetic.RankLossThresholdExample where

open import Data.Nat.Base using (_*_; _^_; _≤_; z≤n; s≤s; _<_; >-nonZero)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.RankLossThreshold using (relative-rank)

-- 1 ≤ 2^4, so 3^4 · 1 ≤ 3^4 · 2^4 = 2^4 · 3^4.
one≤16 : 1 ≤ 2 ^ 4
one≤16 = s≤s z≤n

hyp : 3 ^ 4 * 1 ≤ 2 ^ 4 * (3 ^ 4)
hyp = NP.≤-trans
  (NP.*-monoʳ-≤ (3 ^ 4) one≤16)
  (NP.≤-reflexive (NP.*-comm (3 ^ 4) (2 ^ 4)))

-- 2 ≤ 81.
two≤R : 2 * 1 ≤ 1 * (3 ^ 4)
two≤R = relative-rank 2 1 2 3 4 1 (3 ^ 4)
  {s≤s z≤n} {s≤s (s≤s (s≤s z≤n))} {>-nonZero (s≤s z≤n)}
  NP.≤-refl hyp

computed : 3 ^ 4 ≡ 81
computed = refl
