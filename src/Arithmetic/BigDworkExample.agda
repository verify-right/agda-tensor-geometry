{-# OPTIONS --safe --without-K #-}
-- Ghost components of the big Witt vector a_d = d: g_4 = 1·1⁴ + 2·2² + 4·4 = 25, g_3 = 1 + 3·3 = 10 and
-- g_6 = 1 + 2·2³ + 3·3² + 6·6 = 80. Dwork's congruence g_{2·3} ≡ g_3 mod 2 holds: 80 − 10 = 70.
module Arithmetic.BigDworkExample where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.BigDwork using (ghost)

a : ℕ → ℤ
a d = + d

g4 : ghost a 4 ≡ + 25
g4 = refl

g6 : ghost a 6 ≡ + 80
g6 = refl

g3 : ghost a 3 ≡ + 10
g3 = refl

-- Necessity at p = 2, n = 2 = 2¹, k = 1: 2² ∣ g₄ − g₂ = 25 − 5 = 20.
open import Data.Nat.Primality using (prime[2])
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Nat.Divisibility using (divides)
import Arithmetic.BigDworkNecessary 0 prime[2] as N2
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Arithmetic.DiagonalNecessity using (pw)

g2 : ghost a 2 ≡ + 5
g2 = refl

congruence : pw 2 2 ∣ (ghost a 4 ℤ.- ghost a 2)
congruence = N2.dwork-necessary a 2 1 (s≤s z≤n) (divides 1 refl)
