{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.LowErrorDot`.
--
-- xs = [3, −2, 1, 0] has entries bounded by 2^2, ys = [−1, 2, 2, −2] by 2^1, and length 4 = 2^2.
-- The dot product is −3 − 4 + 2 + 0 = −5, and the bound is 2^((2+1)+2) = 32.
--
-- Precision form: the numerators ys over denominator 2^3 have 2^2 · ∣ℓ∣ ≤ 8, a low error at level 2.
-- With weights xs the dot product −5 satisfies 2^2 · 5 = 20 ≤ 2^((2+3)+2) = 128.
module Arithmetic.LowErrorDotExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.Nat.Properties using (_≤?_)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.HeightCalculus using (Bound; dot)
open import Arithmetic.LowErrorDot

xs ys : List ℤ
xs = + 3 ∷ -[1+ 1 ] ∷ + 1 ∷ + 0 ∷ []
ys = -[1+ 0 ] ∷ + 2 ∷ + 2 ∷ -[1+ 1 ] ∷ []

dot-value : dot xs ys ≡ -[1+ 4 ]
dot-value = refl

xs-bounded : All (Bound 4) xs
xs-bounded = from-yes (3 ≤? 4) ∷ from-yes (2 ≤? 4) ∷ from-yes (1 ≤? 4) ∷ from-yes (0 ≤? 4) ∷ []

ys-bounded : All (Bound 2) ys
ys-bounded = from-yes (1 ≤? 2) ∷ from-yes (2 ≤? 2) ∷ from-yes (2 ≤? 2) ∷ from-yes (2 ≤? 2) ∷ []

-- ∣−5∣ ≤ 32.
example : Bound 32 (dot xs ys)
example = low-error-dot 2 1 2 xs ys (from-yes (4 ≤? 4)) (lookup xs-bounded) (lookup ys-bounded)

ys-low : All (LowError 2 3) ys
ys-low = from-yes (4 ≤? 8) ∷ from-yes (8 ≤? 8) ∷ from-yes (8 ≤? 8) ∷ from-yes (8 ≤? 8) ∷ []

-- 4 · ∣−5∣ = 20 ≤ 128.
example-cleared : LowError 2 7 (dot xs ys)
example-cleared = low-error-dot-cleared 2 2 3 2 xs ys (from-yes (4 ≤? 4)) (lookup xs-bounded) (lookup ys-low)
