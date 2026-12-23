{-# OPTIONS --safe --without-K #-}
-- p = 2, v = 2 (q = 4), parts (2,1,1): multinomial = 12 = 2·6, so 2 ∣ 12.
module Arithmetic.FrobeniusMultinomialExample where

open import Data.Nat.Base
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.Multinomial using (multinomial)
open import Arithmetic.FrobeniusMultinomial 0 using (frobenius-multinomial; positives)

value : multinomial (2 ∷ 1 ∷ 1 ∷ []) ≡ 12
value = refl

divisible : 2 ∣ multinomial (2 ∷ 1 ∷ 1 ∷ [])
divisible = divides 6 refl

-- The theorem applies: p = 2 prime, 2 + 1 + 1 = 2², three positive parts.
-- (Prime 2 is supplied by `Data.Nat.Primality.prime?`.)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (toWitness)
theorem : 2 ∣ multinomial (2 ∷ 1 ∷ 1 ∷ [])
theorem = frobenius-multinomial (toWitness {a? = prime? 2} _) 2 (2 ∷ 1 ∷ 1 ∷ []) refl (s≤s (s≤s z≤n))
