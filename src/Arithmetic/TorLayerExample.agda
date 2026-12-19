{-# OPTIONS --safe --without-K #-}
-- The p = 2 case of `Arithmetic.TorLayer`, by evaluation.
--
-- M = ℤ/2 ⊕ ℤ/4 ⊕ ℤ/8 has exponents (1, 2, 3). With coefficients ℤ/4 (k = 2):
--   per factor, both Tor₁(ℤ/4, ℤ/2^e) and (ℤ/2^e) ⊗ ℤ/4 have order 2^min(2,e);
--   the total layer length is min(2,1) + min(2,2) + min(2,3) = 1 + 2 + 2 = 5,
-- which is the number brute-force group computation gives in `checks/check_tor_layer.py` for the chain (2,4,8).
module Arithmetic.TorLayerExample where

open import Data.Nat.Base using (ℕ; _^_; _⊓_; _∸_)
open import Data.Nat.GCD using (gcd)
open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.TorLayer using (layer; tor-order; tensor-order; kernel-exponent)

-- Orders of the two terms at e = 3, k = 2: both 4.
tor-3-2 : 2 ^ (3 ∸ (3 ∸ 2)) ≡ 4
tor-3-2 = refl

tensor-3-2 : gcd (2 ^ 2) (2 ^ 3) ≡ 4
tensor-3-2 = refl

-- The same numbers from the general theorems.
tor-general : 2 ^ (3 ∸ (3 ∸ 2)) ≡ 2 ^ (2 ⊓ 3)
tor-general = tor-order 2 2 3

tensor-general : gcd (2 ^ 2) (2 ^ 3) ≡ 2 ^ (2 ⊓ 3)
tensor-general = tensor-order 2 2 3

-- Layer length of ℤ/2 ⊕ ℤ/4 ⊕ ℤ/8 with coefficients ℤ/4.
exponents : List ℕ
exponents = 1 ∷ 2 ∷ 3 ∷ []

layer-value : layer 2 exponents ≡ 5
layer-value = refl
