{-# OPTIONS --safe --without-K #-}
-- Signed binary expansion with one common sign.
--
-- Every natural number n < 2^k has k binary digits d₀,…,d_{k−1} ∈ {0,1} with n = Σ_i d_i·2^i
-- (`bits-value`). Every integer z with ∣z∣ < 2^k is therefore s·Σ_i d_i·2^i for its sign s and the digits
-- of ∣z∣ (`signed-digits`). For k = 0 the digit vector is empty and the hypothesis forces z = 0.
-- Digits have type Fin 2, so a digit outside {0,1} cannot be written down. Digits are least significant
-- first; `value` is Horner evaluation, value (d ∷ ds) = d + 2·value ds, matching the standard library
-- division identity `m≡m%n+[m/n]*n`.
-- Source: T. Eto, The Integers We Thought We Knew, v1, proof of Theorem 4.3, step E4,
-- https://hexagonmath.org/pdf/2612.04265v1#page=15 . This module states the finite digit expansion only.
module Arithmetic.SignedDigits where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; _+_; _*_; _^_; _<_; _%_; _/_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n<n; m<n*o⇒m/o<n)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Integer.Base using (ℤ; ∣_∣; sign; _◃_)
open import Data.Integer.Properties using (◃-inverse)
open import Data.Sign.Base using (Sign)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- Binary digit.
Digit : Set
Digit = Fin 2

-- Value of a little-endian digit vector: Σ_i d_i·2^i, by Horner's rule.
value : ∀ {k} → Vec Digit k → ℕ
value []       = 0
value (d ∷ ds) = toℕ d + value ds * 2

-- The first k binary digits of n (least significant first).
bits : (k : ℕ) → ℕ → Vec Digit k
bits zero    n = []
bits (suc k) n = fromℕ< (m%n<n n 2) ∷ bits k (n / 2)

-- Correctness: the k digits of n < 2^k evaluate back to n.
bits-value : ∀ k n → n < 2 ^ k → value (bits k n) ≡ n
bits-value zero    zero    _ = refl
bits-value zero    (suc n) (s≤s ())
bits-value (suc k) n n<2^sk =
  trans (cong₂ _+_ (toℕ-fromℕ< (m%n<n n 2)) (cong (_* 2) (bits-value k (n / 2) half<)))
        (sym (m≡m%n+[m/n]*n n 2))
  where
  half< : n / 2 < 2 ^ k
  half< = m<n*o⇒m/o<n (subst (n <_) (NP.*-comm 2 (2 ^ k)) n<2^sk)

-- E4: an integer of absolute value below 2^k is a common sign times a k-digit binary number.
signed-digits : ∀ k (z : ℤ) → ∣ z ∣ < 2 ^ k →
                Σ Sign λ s → Σ (Vec Digit k) λ ds → z ≡ s ◃ value ds
signed-digits k z bound =
  sign z , bits k ∣ z ∣ , sym (trans (cong (sign z ◃_) (bits-value k ∣ z ∣ bound)) (◃-inverse z))
