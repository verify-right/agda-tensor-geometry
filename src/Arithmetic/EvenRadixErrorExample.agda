{-# OPTIONS --safe --without-K #-}
-- A computed instance of `Arithmetic.EvenRadixError`.
--
-- Take the even radix D = 2k = 6 (k = 3), n = 3 places and the lower
-- exponent h = 2. Then Dⁿ = 216 and 2ʰ = 4. Instantiating
-- `even-radix-error-∣` at z = Dⁿ itself (so Dⁿ ∣ z holds reflexively)
-- gives 4 ∣ 216 with quotient 54, and `even-radix-error-≤` gives
-- 4 ≤ 216.
module Arithmetic.EvenRadixErrorExample where

open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
open import Data.Integer.Base using (+_; _*_)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.EvenRadixError

-- h = 2 ≤ n = 3; 1 ≤ k = 3.
h≤n : 2 ℕ.≤ 3
h≤n = s≤s (s≤s z≤n)

1≤k : 1 ℕ.≤ 3
1≤k = s≤s z≤n

-- 2² ∣ 6³, with quotient 54.
divides : two ^ 2 ∣ (two * (+ 3)) ^ 3
divides = even-radix-error-∣ 3 3 2 ((two * (+ 3)) ^ 3) h≤n (∣-refl _)

divides-quotient : proj₁ divides ≡ + 54
divides-quotient = refl

-- 2² ≤ 6³, i.e. 4 ≤ 216.
bounded : 2 ℕ.^ 2 ℕ.≤ (2 ℕ.* 3) ℕ.^ 3
bounded = even-radix-error-≤ 3 3 2 1≤k h≤n
