{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.PlanarHull: the endpoints of a segment lie
-- in its hull, with an explicit weight list.
module Arithmetic.PlanarHullExample where

open import Arithmetic.PlanarHull
open import Arithmetic.Segment using (Seg; seg-left; seg-right)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

q : ℕ → ℚ
q n = (+ n) / 1

A : List (ℚ × ℚ)
A = (0ℚ , 0ℚ) ∷ (q 2 , 0ℚ) ∷ []

-- The weight list witnessing that (2,0) is in the hull.
right-in-hull : InHull A (q 2 , 0ℚ)
right-in-hull = hull-seg (here refl) (there (here refl)) (seg-right (0ℚ , 0ℚ) (q 2 , 0ℚ))

weights : proj₁ right-in-hull ≡ ((1ℚ Data.Rational.Base.- 1ℚ , (0ℚ , 0ℚ)) ∷ (1ℚ , (q 2 , 0ℚ)) ∷ [])
weights = refl
