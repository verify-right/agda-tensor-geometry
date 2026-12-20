{-# OPTIONS --safe --without-K #-}
-- Executable checks for `Arithmetic.SignedDigits`.
module Arithmetic.SignedDigitsExample where

open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Integer.Base using (-[1+_]; +_)
open import Data.Sign.Base using (Sign)
open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SignedDigits

-- 6 = 0·1 + 1·2 + 1·4 (little-endian), padded to 4 digits.
bits-6 : bits 4 6 ≡ zero ∷ suc zero ∷ suc zero ∷ zero ∷ []
bits-6 = refl

-- −6 = − (0·1 + 1·2 + 1·4): sign − and the digits of 6.
neg-6-sign : proj₁ (signed-digits 3 -[1+ 5 ] (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))) ≡ Sign.-
neg-6-sign = refl

neg-6-digits : proj₁ (proj₂ (signed-digits 3 -[1+ 5 ] (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))) ≡ zero ∷ suc zero ∷ suc zero ∷ []
neg-6-digits = refl

-- k = 0: only zero fits, with no digits.
zero-digits : proj₁ (proj₂ (signed-digits 0 (+ 0) (s≤s z≤n))) ≡ []
zero-digits = refl
