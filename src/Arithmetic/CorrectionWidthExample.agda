{-# OPTIONS --safe --without-K #-}
-- Computed instance of `Arithmetic.CorrectionWidth`.
--
-- xs tags widths 2 (ordinary), 3 and 4 (high), 1 and 5 (low). ordinary-sum = 2, high-sum = 7,
-- low-sum = 6, total = 15 = 2 + 7 + 6, and length xs = 5 ≤ 15. Taking a = 7 bounds both
-- high-sum = 7 ≤ 7 and low-sum = 6 ≤ 7, so high-sum + low-sum = 13 ≤ 2 * 7 = 14.
module Arithmetic.CorrectionWidthExample where

open import Data.Nat.Base using (z≤n; s≤s; z<s; _+_; _*_; _≤_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CorrectionWidth

xs : List Item
xs = (ordinary , 2) ∷ (high , 3) ∷ (low , 1) ∷ (high , 4) ∷ (low , 5) ∷ []

xs-positive : Positive xs
xs-positive = z<s ∷ z<s ∷ z<s ∷ z<s ∷ z<s ∷ []

ordinary-value : ordinary-sum xs ≡ 2
ordinary-value = refl

high-value : high-sum xs ≡ 7
high-value = refl

low-value : low-sum xs ≡ 6
low-value = refl

total-value : total xs ≡ 15
total-value = refl

split : total xs ≡ ordinary-sum xs + high-sum xs + low-sum xs
split = total-split xs

length-bound : length xs ≤ total xs
length-bound = length-≤-total xs-positive

high-bound : high-sum xs ≤ 7
high-bound = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))

low-bound : low-sum xs ≤ 7
low-bound = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))

combined-bound : high-sum xs + low-sum xs ≤ 2 * 7
combined-bound = high+low-≤-2*a {xs} {7} high-bound low-bound
