{-# OPTIONS --safe --without-K #-}
-- Tensor.Extraction.slots counts the free exponents in a coefficient split.
-- Probability.FixedWeight.choose is the Pascal coefficient. The two functions
-- obey the same recurrence, so slots m t ≡ choose (t + m) m. This is the
-- standard identification of that recurrence with C(t + m, m).
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.SlotCount {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc; +-identityʳ; n<1+n)
open import Probability.FixedWeight using (choose; choose-above)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.Extraction R P L using (slots)

private
  -- C(n, n) = 1. Pascal's rule gives C(n + 1, n + 1) = C(n, n) + C(n, n + 1),
  -- and C(n, n + 1) = 0 by choose-above.
  choose-diag : ∀ n → choose n n ≡ 1
  choose-diag zero = refl
  choose-diag (suc n) =
    trans (cong (choose n n +_) (choose-above n (suc n) (n<1+n n)))
      (trans (+-identityʳ (choose n n)) (choose-diag n))

-- The copy count is the binomial coefficient C(t + m, m).
slots≡choose : ∀ m t → slots m t ≡ choose (t + m) m
slots≡choose zero t = refl
slots≡choose (suc m) zero = sym (choose-diag (suc m))
slots≡choose (suc m) (suc t) =
  trans (cong₂ _+_ (slots≡choose m (suc t)) (slots≡choose (suc m) t))
        (cong (λ n → choose n m + choose (t + suc m) (suc m)) (sym (+-suc t m)))
