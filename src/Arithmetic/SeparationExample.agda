{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.Separation. Every point is separated from
-- the empty set by the zero vector; the nearest-point computation behind
-- the nonempty case is checked in Arithmetic.SegmentExample.
module Arithmetic.SeparationExample where

open import Arithmetic.PlanarHull using (hull-empty)
open import Arithmetic.Separation
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; [])
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

x : ℚ × ℚ
x = (+ 1) / 2 , (+ 1) / 1

empty-separator : proj₁ (sep [] x hull-empty) ≡ (0ℚ , 0ℚ)
empty-separator = refl
