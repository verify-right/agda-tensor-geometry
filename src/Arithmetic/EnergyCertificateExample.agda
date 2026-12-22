{-# OPTIONS --safe --without-K #-}
-- Arithmetic.EnergyCertificate on numbers: r = 4, certificate (A, B) = (3, 2),
-- d = 3, m = 2. The rank ρ = 2 satisfies (ρ · B^2)^3 = 512 ≤ 729 = (A^2)^3,
-- which reflects to ρ · B^2 = 8 ≤ 9 = A^2. The rank ρ = 3 fails the power
-- comparison: 12^3 = 1728 > 729.
module Arithmetic.EnergyCertificateExample where

open import Data.Nat.Base using (ℕ; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Nullary using (yes; no)
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (True; toWitness)
open import Arithmetic.EnergyCertificate

cert-3-2 : RationalCertificate 4
cert-3-2 = from-bound 3 2 (s≤s z≤n) (s≤s z≤n) (toWitness {a? = 4 ≤? 8} _)

power-ok : (2 * 2 ^ 2) ^ 3 ≤ (3 ^ 2) ^ 3
power-ok = toWitness {a? = (2 * 2 ^ 2) ^ 3 ≤? (3 ^ 2) ^ 3} _

reflected : 2 * 2 ^ 2 ≤ 3 ^ 2
reflected = power-comparison 3 2 2 3 2 (s≤s z≤n) power-ok
