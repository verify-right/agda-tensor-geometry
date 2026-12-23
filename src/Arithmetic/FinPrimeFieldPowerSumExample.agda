{-# OPTIONS --safe --without-K #-}
-- 𝔽₅: S_m = Σ_{θ∈𝔽₅} θ^m vanishes for m ≤ 3 and S₄ = 4 = −1. For f = 1 + 2X + 3X²: f(0) = 1, and
-- f(1) + f(2) + f(3) + f(4) = 1 + 2 + 4 + 2 = 4 = −f(0).
module Arithmetic.FinPrimeFieldPowerSumExample where

open import Data.Nat.Base using (suc; s≤s; z≤n)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; _∷_; [])
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

prime5 : Prime 5
prime5 = toWitness {a? = prime? 5} _

import Arithmetic.FinPrimeField 3 prime5 as F5
open import Arithmetic.FinPrimeFieldPowerSum 3 prime5

f : List (Fin 5)
f = F5.reduce 1 ∷ F5.reduce 2 ∷ F5.reduce 3 ∷ []

_ : S 3 ≡ F5.𝟘
_ = power-sum 3 (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))

_ : S 4 ≡ F5.reduce 4
_ = refl

_ : eval f F5.𝟘 ≡ F5.⊖ sumN 4 (λ i → eval f (F5.reduce (suc i)))
_ = constant-term f (s≤s (s≤s (s≤s (s≤s z≤n))))
