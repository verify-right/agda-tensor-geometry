{-# OPTIONS --safe --without-K #-}
-- Divisors 12 = 2²·3 and 18 = 2·3² as exponent vectors over the primes (2, 3).
-- rel a b = Σ (aᵢ ∸ bᵢ) is the exponent of [lcm(a,b) : b]:
-- lcm = 36, [36 : 18] = 2, so rel 12 18 = 1; [36 : 12] = 3, so rel 18 12 = 1; dist = 2.
module Lattice.ExponentVectorsExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Lattice.ExponentVectors as E
open E 2 using (Exp; exponent-valuation; L)
import Lattice.Valued
open Lattice.Valued L using (rel; dist)

d12 d18 : Exp
d12 fz = 2
d12 (fs fz) = 1
d18 fz = 1
d18 (fs fz) = 2

rel-12-18 : rel exponent-valuation d12 d18 ≡ 1
rel-12-18 = refl

dist-12-18 : dist exponent-valuation d12 d18 ≡ 2
dist-12-18 = refl
