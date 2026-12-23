{-# OPTIONS --safe --without-K #-}
-- Sorting the weights (3, 1, 2): the sorted values are 1, 2, 3 and `pos` lists the indices 1, 2, 0.
module Fin.SelectionSortExample where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Fin.SelectionSort

w : Fin 3 → ℕ
w zero = 3
w (suc zero) = 1
w (suc (suc zero)) = 2

sorted-values : (e (sorting w) 0 ≡ 1) × (e (sorting w) 1 ≡ 2) × (e (sorting w) 2 ≡ 3)
sorted-values = refl , refl , refl

positions : (pos (sorting w) zero ≡ suc zero) × (pos (sorting w) (suc zero) ≡ suc (suc zero)) × (pos (sorting w) (suc (suc zero)) ≡ zero)
positions = refl , refl , refl
