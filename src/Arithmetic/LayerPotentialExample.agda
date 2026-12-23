{-# OPTIONS --safe --without-K #-}
module Arithmetic.LayerPotentialExample where

open import Data.Nat.Base using (suc; zero)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.LayerPotential

-- One element on level 2 and none on level 1: Π = 2²·1 = 4.
_ : pot (0 ∷ 1 ∷ []) ≡ 4
_ = refl

-- Moving it to level 1 lowers Π by 2.
m : Move 2 (0 ∷ 1 ∷ []) (1 ∷ 0 ∷ []) 2
m = down

_ : pot (1 ∷ 0 ∷ []) ≡ 2
_ = refl

-- Deleting it then lowers Π by 2 more; the run has two steps ≤ Π = 4.
run : Run (0 ∷ 1 ∷ []) (0 ∷ 0 ∷ []) 2
run = (2 , down) ▷ ((2 , drop) ▷ stop)

_ = budget run
