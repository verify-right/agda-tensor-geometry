{-# OPTIONS --safe --without-K #-}
-- Worked examples for `Arithmetic.SectorCrossings`, checked by evaluation.
module Arithmetic.SectorCrossingsExample where

open import Data.Nat.Base using (_+_; _*_)
open import Data.Integer.Base using (+_; -_)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Probability.FactorialInversion using (alt)
open import Arithmetic.SectorCrossings

-- The only ordered pair of positions is j = 0 < i = 1: k₁ · l₀ = 3 · 2.
two : crossings ((1 , 2) ∷ (3 , 4) ∷ []) ≡ 6
two = refl

-- Three sectors: k₁l₀ + k₂l₀ + k₂l₁ = 3·2 + 5·2 + 5·4 = 36.
three : crossings ((1 , 2) ∷ (3 , 4) ∷ (5 , 6) ∷ []) ≡ 36
three = refl

-- `crossings-++` on xs = [(1,2),(3,4)], ys = [(5,6)]: c(xs) + c(ys) + sumL(xs) · sumK(ys) = 6 + 0 + 6 · 5.
split : crossings ((1 , 2) ∷ (3 , 4) ∷ []) + crossings ((5 , 6) ∷ [])
          + sumL ((1 , 2) ∷ (3 , 4) ∷ []) * sumK ((5 , 6) ∷ []) ≡ 36
split = refl

-- An odd cross term flips the sign: c([(0,1)] ++ [(1,0)]) = 1.
flip : alt (crossings (((0 , 1) ∷ []) ++ ((1 , 0) ∷ []))) ≡ - (+ 1)
flip = refl
