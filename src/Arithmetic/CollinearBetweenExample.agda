{-# OPTIONS --safe --without-K #-}
-- Use of Arithmetic.CollinearBetween on a = (0,0), b = (2,0), c = (1,0).
-- The result is stated, not evaluated: normalising the rational dot
-- products of the case analysis is expensive and adds no information.
module Arithmetic.CollinearBetweenExample where

open import Arithmetic.CollinearBetween
open import Arithmetic.Segment using (Seg)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (refl)

q : ℕ → ℚ
q n = (+ n) / 1

a b c : ℚ × ℚ
a = 0ℚ , 0ℚ
b = q 2 , 0ℚ
c = q 1 , 0ℚ

one-between : Seg b c a ⊎ Seg c a b ⊎ Seg a b c
one-between = collinear-between a b c refl
