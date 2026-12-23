{-# OPTIONS --safe --without-K #-}
-- Over ℤ: the weight of [0,2] is 1 and of [2,0] is 0 (by evaluation and by the two lemmas).
module Arithmetic.IncreasingWeightExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Nat.Base using (z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.CauchyBinet +-*-commutativeRing using (increasing-weight)
open import Arithmetic.IncreasingWeight +-*-commutativeRing

up down : Vec (Fin 3) 2
up = zero ∷ suc (suc zero) ∷ []
down = suc (suc zero) ∷ zero ∷ []

up-weight : increasing-weight up ≡ + 1
up-weight = weight-yes up (z≤n , s≤s z≤n , tt)

down-weight : increasing-weight down ≡ + 0
down-weight = refl
