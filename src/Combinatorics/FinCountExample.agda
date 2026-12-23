{-# OPTIONS --safe --without-K #-}
module Combinatorics.FinCountExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.FinCount

-- Even points of Fin 5: 0, 2, 4.
even : Fin 5 → Bool
even fz = true
even (fs fz) = false
even (fs (fs fz)) = true
even (fs (fs (fs fz))) = false
even (fs (fs (fs (fs fz)))) = true

count-even : cnt even ≡ 3
count-even = refl

-- Removing the point 2 leaves two.
count-cleared : cnt (clear even (fs (fs fz))) ≡ 2
count-cleared = refl

law : cnt even ≡ suc (cnt (clear even (fs (fs fz))))
law = cnt-clear even (fs (fs fz)) refl
