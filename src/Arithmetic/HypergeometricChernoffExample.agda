{-# OPTIONS --safe --without-K #-}
-- Numerical instances of Arithmetic.HypergeometricChernoff.
-- N = 4 positions, the first M = 2 marked, samples of A = 2 positions: C(4,2) = 6 samples,
-- with X = 0, 1, 2 marked in 1, 4, 1 of them.  Every claim is checked by `refl` / normalisation.
module Arithmetic.HypergeometricChernoffExample where

open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _^_; _≤_; _<ᵇ_; _≤ᵇ_; z≤n; s≤s)
open import Data.Fin.Base using (toℕ)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (Vector; weight; zeros; choose)
open import Arithmetic.HypergeometricChernoff

S : Vector 4
S i = toℕ i <ᵇ 2

-- 1 + 4 + 1 samples.
total-samples : sampled S 2 (λ _ → 1) ≡ 6
total-samples = refl

-- Σ_x x · #(X = x) = 4 + 2 = 6;  bound: 6·4 ≤ C(2,1)·2·6 = 24.
first-moment : sampled S 2 (λ x → choose x 1) ≡ 6
first-moment = refl

first-moment-bound : 6 * 4 ^ 1 ≤ choose 2 1 * 2 ^ 1 * choose 4 2
first-moment-bound = factorial-moment-bound S 2 1

-- r = 5 exceeds N: no division occurs and both sides are 0.
high-moment-bound : 0 * 4 ^ 5 ≤ choose 2 5 * 2 ^ 5 * choose 4 2
high-moment-bound = factorial-moment-bound S 2 5

-- z = 1 (u = v = 1): Σ 2^x · #(X = x) = 1 + 8 + 4 = 13;  13·16 = 208 ≤ (2+4)²·6 = 216.
mgf-value : sampled S 2 (λ x → (1 + 1) ^ x * 1 ^ (2 ∸ x)) ≡ 13
mgf-value = refl

mgf-instance : 13 * 4 ^ 2 ≤ (2 * 1 + 4 * 1) ^ 2 * choose 4 2
mgf-instance = mgf-bound S 2 1 1

-- #(X ≥ 2) = 1;  1·(2²·1⁰)·16 = 64 ≤ 216.
upper-count : sampled S 2 (λ x → if 2 ≤ᵇ x then 1 else 0) ≡ 1
upper-count = refl

upper-instance : (1 * ((1 + 1) ^ 2 * 1 ^ (2 ∸ 2))) * 4 ^ 2 ≤ (2 * 1 + 4 * 1) ^ 2 * choose 4 2
upper-instance = upper-tail S 2 2 1 1

-- #(X ≤ 0) = 1;  zeros S = 2 plays the role of M for the unmarked positions.
lower-count : sampled S 2 (λ x → if x ≤ᵇ 0 then 1 else 0) ≡ 1
lower-count = refl

lower-instance : (1 * ((1 + 1) ^ (2 ∸ 0) * 1 ^ 0)) * 4 ^ 2 ≤ (2 * 1 + 4 * 1) ^ 2 * choose 4 2
lower-instance = lower-tail S 2 0 1 1 z≤n
