{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.HighCorrectionProduct`.
--
-- Three factors 8, 12, 6 with exponents 3, 2, 1: 2^3 ∣ 8, 2^2 ∣ 12,
-- 2^1 ∣ 6. The total exponent is 3+2+1 = 6 and the product is
-- 8·12·6 = 576 = 2^6·9, so 2^6 divides it with quotient 9. The same
-- product is also divisible by 2^4 (16·36 = 576), the ≤-weakened case
-- with k = 4 ≤ 6. The empty list gives the trivial base case
-- 2^0 = 1 ∣ 1.
module Arithmetic.HighCorrectionProductExample where

open import Data.Nat.Base as ℕ using (z≤n; s≤s)
open import Data.Integer.Base using (+_)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.HighCorrectionProduct

triple : All Divides2^ ((+ 8 , 3) ∷ (+ 12 , 2) ∷ (+ 6 , 1) ∷ [])
triple = (+ 1 , refl) ∷ (+ 3 , refl) ∷ (+ 3 , refl) ∷ []

full : two ^ total-exponent ((+ 8 , 3) ∷ (+ 12 , 2) ∷ (+ 6 , 1) ∷ [])
     ∣ total-product ((+ 8 , 3) ∷ (+ 12 , 2) ∷ (+ 6 , 1) ∷ [])
full = high-correction-product-∣ _ triple

full-quotient : proj₁ full ≡ + 9
full-quotient = refl

weaker : two ^ 4 ∣ total-product ((+ 8 , 3) ∷ (+ 12 , 2) ∷ (+ 6 , 1) ∷ [])
weaker = high-correction-product-≤∣ _ 4 (s≤s (s≤s (s≤s (s≤s z≤n)))) triple

weaker-quotient : proj₁ weaker ≡ + 36
weaker-quotient = refl

empty-case : two ^ total-exponent [] ∣ total-product []
empty-case = high-correction-product-∣ [] []

empty-quotient : proj₁ empty-case ≡ + 1
empty-quotient = refl
