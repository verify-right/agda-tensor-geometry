{-# OPTIONS --safe --without-K #-}
-- Tor₁(ℤ/6, ℤ/4) has order gcd(6, 4) = 2, computed by `Arithmetic.CyclicTor`.
-- The kernel of multiplication by 6 on ℤ/4 is {0, 2}: the two multiples of n′ = 4 / 2 = 2 below 4.
module Arithmetic.CyclicTorExample where

open import Data.Nat.Base using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CyclicTor using (g; n′)

order : g 6 4 ≡ 2
order = refl

step : n′ 6 4 ≡ 2
step = refl

-- The two kernel elements, as multiples of n′.
first : n′ 6 4 Data.Nat.Base.* 0 ≡ 0
first = refl
  where open import Data.Nat.Base using (_*_)

second : n′ 6 4 Data.Nat.Base.* 1 ≡ 2
second = refl
  where open import Data.Nat.Base using (_*_)
