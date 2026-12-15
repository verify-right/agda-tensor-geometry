{-# OPTIONS --safe --without-K #-}
-- p = 2. The all-ones coordinate sequence x = (1,1,1,…) has ghost components w_m = 2^(m+1) − 1 = 1, 3, 7, 15.
-- The Dwork congruences 2^(h+1) ∣ w_(h+1) − w_h hold (`ghost-Dwork`), and the construction of coordinates from
-- these ghost components returns x (`round-trip`). The construction hides its quotients behind `abstract`
-- (to keep type checking fast), so only the ghost values are computed here.
module Arithmetic.IntegerDworkExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (prime[2])
open import Data.Integer.Base using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.GhostLift using (ghost)
open import Arithmetic.IntegerDwork 0 prime[2]

ones : ℕ → ℤ
ones _ = + 1

w : ℕ → ℤ
w m = ghost 2 m ones

open import Data.Product.Base using (_×_; _,_)

w-values : (w 0 ≡ + 1) × (w 1 ≡ + 3) × (w 2 ≡ + 7) × (w 3 ≡ + 15)
w-values = refl , refl , refl , refl

-- Recovered coordinates are the original ones.
recovered : ∀ i → Construct.coordinate w (ghost-Dwork ones) i ≡ + 1
recovered = round-trip ones
