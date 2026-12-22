{-# OPTIONS --safe --without-K #-}
-- Computational check of Arithmetic.SquareCentrePacking at a small L.
module Arithmetic.SquareCentrePackingExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Arithmetic.SquareCentrePacking 3 as Pack using (pack)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

-- Four labels in Fin 3: o = 0, o′ = 1, p = 2, p′ = 0.
label-o label-o′ label-p label-p′ : Fin 3
label-o = zero
label-o′ = suc zero
label-p = suc (suc zero)
label-p′ = zero

-- A second 4-tuple differing only by swapping the two middle labels (o′ and p).
swapped-o swapped-o′ swapped-p swapped-p′ : Fin 3
swapped-o = label-o
swapped-o′ = label-p
swapped-p = label-o′
swapped-p′ = label-p′

-- The two tuples are unequal in their second and third components.
tuples-differ : ¬ (label-o′ ≡ swapped-o′)
tuples-differ ()

-- Their packed Fin values differ: this computes by evaluating both sides.
packed-differ : ¬ (pack label-o label-o′ label-p label-p′ ≡ pack swapped-o swapped-o′ swapped-p swapped-p′)
packed-differ ()
