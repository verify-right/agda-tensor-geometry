{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.TemplateProduct`.
--
-- Ordinary entries (row-18 decompositions X = Z + G + L):
--   cancel : Z = −100, G = 101, L = 0, so X = 1 with M = 1, e = 0. Its remainder Z + G = 1 is small
--            although Z and G are large and cancel.
--   three  : Z = 3, G = 0, L = 1, so X = 4 with M = 4, e = 1. Remainder 3, capacity 5.
-- High entries:
--   big    : x = −3·2^40 with exponent 40.
--   small  : x = −3·2^4 with exponent 4.
--   vanish : x = 0 with exponent 64. For x ≠ 0, 2^e ∣ x forces ∣x∣ ≥ 2^e, so 0 is the only high value
--            that is small compared with 2^e.
--
-- [cancel, big, three]: the product is 1·(−3·2^40)·3 = −9·2^40 and the ordinary subproduct is 3, with
-- capacity (1+0)·(4+1) = 5. The full product is far larger than 5; all of its size sits in 2^40.
-- [three, vanish]: the product is 0 = 3·(0·2^64).
-- [cancel, small, three]: as the first list with 2^4 in place of 2^40. Here the quotient c = −3
-- extracted from the proof of `template-product` is checked by evaluation.
-- []: the product is 1, E = 0 and c = 1.
--
-- For the 2^40 and 2^64 lists the factorization is checked by direct computation instead. Evaluating
-- `proj₁ (template-product es)` reduces the integer ring-law proofs inside
-- `Arithmetic.HighCorrectionProduct.high-correction-product-∣`, which recurse in unary on the
-- naturals, and exhausts an 8 GB heap at 2^40.
module Arithmetic.TemplateProductExample where

import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_; -_; _*_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.HeightCalculus using (Bound)
open import Arithmetic.TemplateRemainder using (Factor; template)
open import Arithmetic.HighCorrectionProduct using (two; _^_)
open import Arithmetic.TemplateProduct

cancel : Factor
cancel = record { Z = - + 100 ; G = + 101 ; L = + 0 ; M = 1 ; e = 0
                ; boundX = NP.≤-refl ; boundL = NP.≤-refl }

three : Factor
three = record { Z = + 3 ; G = + 0 ; L = + 1 ; M = 4 ; e = 1
               ; boundX = NP.≤-refl ; boundL = NP.≤-refl }

big : Entry
big = high (- + 3298534883328) 40 (- + 3 , refl)

small : Entry
small = high (- + 48) 4 (- + 3 , refl)

vanish : Entry
vanish = high (+ 0) 64 (+ 0 , refl)

------------------------------------------------------------------------
-- A large high entry next to a cancelling ordinary entry.

es₁ : List Entry
es₁ = ordinary cancel ∷ big ∷ ordinary three ∷ []

product₁ : product es₁ ≡ - + 9895604649984
product₁ = refl

split₁ : product es₁ ≡ template (ordinary-part es₁) * (- + 3 * two ^ high-exponent es₁)
split₁ = refl

ordinary₁ : template (ordinary-part es₁) ≡ + 3
ordinary₁ = refl

ordinary-bound₁ : Bound 5 (template (ordinary-part es₁))
ordinary-bound₁ = proj₂ (proj₂ (template-product-bound es₁))

------------------------------------------------------------------------
-- A zero high entry with a large exponent.

es₂ : List Entry
es₂ = ordinary three ∷ vanish ∷ []

split₂ : product es₂ ≡ template (ordinary-part es₂) * (+ 0 * two ^ high-exponent es₂)
split₂ = refl

------------------------------------------------------------------------
-- The extracted quotient, on a small instance.

es₃ : List Entry
es₃ = ordinary cancel ∷ small ∷ ordinary three ∷ []

product₃ : product es₃ ≡ - + 144
product₃ = refl

quotient₃ : proj₁ (template-product es₃) ≡ - + 3
quotient₃ = refl

quotient₀ : proj₁ (template-product []) ≡ + 1
quotient₀ = refl
