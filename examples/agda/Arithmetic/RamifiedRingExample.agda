{-# OPTIONS --safe --without-K #-}
-- p = 3, b = 2: the ring ℤ[X]/(X² − 3) on pairs (x , y) = x + yπ, and the nodes of 7 = (21)₃ and 1 = (1)₃.
module Arithmetic.RamifiedRingExample where

open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_; -_; _-_)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Vec.Base as V using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.RamifiedValuationExample using (prime3)
open import Arithmetic.BaseDigits 3 using (digits)
open import Arithmetic.RamifiedWeight 1 prime3 1 using (weight)
open import Arithmetic.RamifiedProduct 1 prime3 1 using (product)
open import Arithmetic.RamifiedDigits 1 prime3 1 using (natural-node)
import Algebra.BinomialQuotient
open import Data.Integer.Properties using (+-*-commutativeRing)
module Q = Algebra.BinomialQuotient +-*-commutativeRing (+ 3) 1

-- (1 + 2π)(4 − π) = 4 + 7π − 2π² = −2 + 7π.
multiply : product (+ 1 ∷ + 2 ∷ []) (+ 4 ∷ - (+ 1) ∷ []) ≡ - (+ 2) ∷ + 7 ∷ []
multiply = refl

-- 1 + X + X² + X³ = 4 + 4X modulo X² − 3.
reduction : Q.reduce (+ 1 ∷ + 1 ∷ + 1 ∷ + 1 ∷ []) ≡ + 4 ∷ + 4 ∷ []
reduction = refl

digits-7 : digits 3 7 ≡ suc zero ∷ suc (suc zero) ∷ zero ∷ []
digits-7 = refl

-- t(7) = π + 2π² = 6 + π. One digit suffices for 1, so t(7) − t(1) = 2π² has weight 2 = 1 + v₃(6).
node-7 : natural-node 7 ≡ + 6 ∷ + 1 ∷ []
node-7 = refl

distance : weight (V.zipWith _-_ (natural-node 7) (natural-node 1)) ≡ just 2
distance = refl
