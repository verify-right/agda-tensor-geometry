{-# OPTIONS --safe --without-K #-}
-- Halving recursions: T 0 ≤ B and T n ≤ A · T ⌊n/2⌋ (n ≥ 1) give
-- T n ≤ A^(bitlength n) · B.  Natural-number arithmetic only; the
-- recursion on n is by structural recursion on fuel ≥ n.
module Arithmetic.HalvingRecursion where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s; ⌊_/2⌋)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

-- Number of binary digits of n, computed with fuel.
digits : ℕ → ℕ → ℕ
digits zero    _       = 0
digits (suc f) zero    = 0
digits (suc f) (suc n) = suc (digits f ⌊ suc n /2⌋)

bitlength : ℕ → ℕ
bitlength n = digits n n

module _ (T : ℕ → ℕ) (A B : ℕ) (base : T 0 ≤ B)
         (halve : ∀ n → T (suc n) ≤ A * T ⌊ suc n /2⌋) where

  fuel : ∀ f n → n ≤ f → T n ≤ A ^ digits f n * B
  fuel zero    zero    _ = N.≤-trans base (N.≤-reflexive (sym (N.+-identityʳ B)))
  fuel (suc f) zero    _ = N.≤-trans base (N.≤-reflexive (sym (N.+-identityʳ B)))
  fuel (suc f) (suc n) (s≤s n≤f) =
    N.≤-trans (halve n)
      (N.≤-trans (N.*-monoʳ-≤ A (fuel f ⌊ suc n /2⌋ (N.≤-trans (N.≤-pred (N.⌊n/2⌋<n n)) n≤f)))
                 (N.≤-reflexive (sym (N.*-assoc A (A ^ digits f ⌊ suc n /2⌋) B))))

  halving-bound : ∀ n → T n ≤ A ^ bitlength n * B
  halving-bound n = fuel n n N.≤-refl
