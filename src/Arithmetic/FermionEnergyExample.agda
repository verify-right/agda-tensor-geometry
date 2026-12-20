{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionEnergyExample where

-- Executable checks for Arithmetic.FermionEnergy, independent of any ring:
-- energy, Toggle and change (occupying mode 2 of 4), and the bounded
-- enumeration, all by computation.

open import Arithmetic.FermionEnergy
open import Arithmetic.FermionBasis using (State)
open import Data.Nat.Base using (_+_; _*_)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Modes 1 and 3 occupied out of 4 (mode 0 is the head): energy
-- (2*1+1) + (2*3+1) = 3 + 7 = 10.
example : State 4
example = false ∷ true ∷ false ∷ true ∷ []

_ : energy example ≡ 10
_ = refl

-- x has only mode 1 occupied; y also occupies mode 2.
x y : State 4
x = false ∷ true ∷ false ∷ false ∷ []
y = false ∷ true ∷ true ∷ false ∷ []

toggle-xy : Toggle true (suc (suc zero)) x y
toggle-xy = skip false (skip true (create-here (false ∷ [])))

-- change recomputes energy y from energy x and the cost 2*2+1 = 5 of mode 2:
-- 3 + 5 = 8.
_ : energy y ≡ 8
_ = refl

_ : energy y ≡ energy x + (2 * 2 + 1)
_ = change (suc (suc zero)) x y toggle-xy

-- change-delete reverses the same toggle: deleting mode 2 from y gives x.
_ : energy y ≡ energy x + (2 * 2 + 1)
_ = change-delete (suc (suc zero)) y x (skip false (skip true (delete-here (false ∷ []))))

-- Of the 16 states of length 4, only the 3 with no mode past 1 occupied,
-- and not both modes 0 and 1 occupied (cost 1+3+1 = ... ), fit a doubled
-- energy budget of 3: {}, {mode 0} (cost 1) and {mode 1} (cost 3); modes 2
-- and 3 cost 5 and 7 on their own, and {0,1} costs 4.
_ : length (enumerate {4} 3) ≡ 3
_ = refl
