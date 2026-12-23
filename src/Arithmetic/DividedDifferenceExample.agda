{-# OPTIONS --safe --without-K #-}
-- Nodes 1, 3, 4 over ℤ (differences 2, 3, 1: not unit-separated, so Arithmetic.VandermondeInverse does not apply).
-- V = (3−1)(4−1)(4−3) = 6 and Σ_l (−1)^{2−l} t_l^k V(t∖t_l) = [k = 2]·6 for k = 0, 1, 2.
module Arithmetic.DividedDifferenceExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.DividedDifference +-*-commutativeRing

t : Vec ℤ 3
t = + 1 ∷ + 3 ∷ + 4 ∷ []

_ : V t ≡ + 6
_ = refl

_ : E t (λ y → powF {3} y fz) ≡ + 0
_ = refl
_ : E t (λ y → powF {3} y (fs fz)) ≡ + 0
_ = refl
_ : E t (λ y → powF {3} y (fs (fs fz))) ≡ + 6
_ = refl

-- The general statement for f = 5 − 2y + 7y²: V(t)·7.
_ : E t (evalV (+ 5 ∷ -[1+ 1 ] ∷ + 7 ∷ [])) ≡ + 42
_ = refl
