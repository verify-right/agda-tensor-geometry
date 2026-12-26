{-# OPTIONS --safe --without-K #-}
-- p = 3, b = 2. The nodes for 7 = (1,2)₃ and 4 = (1,1)₃ differ by π² (weight 2),
-- and the product of π = (0,1) with itself is p = (3,0), of weight 2.
module Arithmetic.RamifiedValuationExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Integer.Base using (+_; _-_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base as V using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (True; toWitness)

prime3 : Prime 3
prime3 = toWitness {a? = prime? 3} _

open import Arithmetic.RamifiedValuation 1 prime3 1
open import Arithmetic.RamifiedWeight 1 prime3 1 using (weight)
open import Arithmetic.RamifiedProduct 1 prime3 1 using (product)
open import Arithmetic.RamifiedNodeDistance 1 prime3 1 using (node)
open import Arithmetic.RamifiedNodes 1 prime3 1 using (difference)

π : V.Vec _ 2
π = + 0 ∷ + 1 ∷ []

π-squared : product π π ≡ + 3 ∷ + 0 ∷ []
π-squared = refl

weight-π² : weight (product π π) ≡ just 2
weight-π² = refl

-- t(7) − t(4) has weight 1 + v₃(7 − 4) = 2.
node-difference : weight (V.zipWith _-_ (node (suc zero ∷ suc (suc zero) ∷ [])) (node (suc zero ∷ suc zero ∷ []))) ≡ just 2
node-difference = refl
