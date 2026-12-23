{-# OPTIONS --safe --without-K #-}
-- Reduction ℤ → 𝔽₅ on small integers, and the homomorphism laws on an instance.
module Arithmetic.ModPExample where

open import Data.Nat.Primality using (Prime; prime?)
open import Data.Integer.Base as Z using (ℤ; +_; -[1+_])
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

prime5 : Prime 5
prime5 = toWitness {a? = prime? 5} _

import Arithmetic.FinPrimeField 3 prime5 as F5
open F5 using (reduce; _⊕_; _⊗_)
open import Arithmetic.ModPHom 3 prime5

-- −3 ≡ 2 (mod 5)
minus-three : modp -[1+ 2 ] ≡ reduce 2
minus-three = refl

-- modp((−3) + 4) = modp(−3) ⊕ modp 4, and modp((−3)·4) = modp(−3) ⊗ modp 4.
sum-instance : modp (-[1+ 2 ] Z.+ + 4) ≡ modp -[1+ 2 ] ⊕ modp (+ 4)
sum-instance = modp-+ -[1+ 2 ] (+ 4)

product-instance : modp (-[1+ 2 ] Z.* + 4) ≡ modp -[1+ 2 ] ⊗ modp (+ 4)
product-instance = modp-* -[1+ 2 ] (+ 4)
