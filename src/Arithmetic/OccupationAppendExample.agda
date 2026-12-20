{-# OPTIONS --safe --without-K #-}
module Arithmetic.OccupationAppendExample where

-- Executable checks for Arithmetic.OccupationAppend.

open import Arithmetic.OccupationAppend
open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (weightFrom; energy)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (_+_)
open import Data.Vec.Base using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- One occupied mode.
occupied : State 1
occupied = true ∷ []

-- Two occupied singletons concatenate to modes 0 and 1: degree 1 + 1 = 2,
-- and energy 1 + 3 = 4, because the second mode is weighed from offset 1.
_ : degree (occupied ++ occupied) ≡ 2
_ = refl

_ : energy (occupied ++ occupied) ≡ 4
_ = refl

_ : energy occupied ≡ 1
_ = refl

_ : weightFrom 1 occupied ≡ 3
_ = refl

_ : energy (occupied ++ occupied) ≡ energy occupied + weightFrom 1 occupied
_ = energy-++ occupied occupied

-- An empty mode in front shifts the occupied suffix by one position:
-- 0 + (2*1+1) = 3.
_ : energy ((false ∷ []) ++ occupied) ≡ 3
_ = refl
