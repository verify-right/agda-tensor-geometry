{-# OPTIONS --safe --without-K #-}
module Arithmetic.BalancedBinaryType where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_)
import Data.Nat.Properties as N
open import Probability.FixedWeight using (choose; absorption; adjacent)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

private
  middle : ∀ n → choose (suc (n + n)) n ≡ choose (suc (n + n)) (suc n)
  middle n = sym (N.*-cancelˡ-≡ _ _ (suc n) (trans (adjacent (suc (n + n)) n)
    (cong (_* choose (suc (n + n)) n) (N.m+n∸n≡m (suc n) n))))

  step : ∀ n → 4 * (suc (n + n) * choose (n + n) n) ≡
    (suc n + suc n) * choose (suc n + suc n) (suc n)
  step n rewrite N.+-suc n n | sym (absorption (n + n) n) | middle n =
    rearrange n (choose (suc (n + n)) (suc n))
    where
    rearrange : ∀ n x → 4 * (suc n * x) ≡ suc (suc (n + n)) * (x + x)
    rearrange = solve-∀

-- Retain only words with equally many occurrences of the two letters.
balanced : ∀ n → 2 ^ (n + n) ≤ suc (n + n) * choose (n + n) n
balanced zero = N.≤-refl
balanced (suc n) = N.≤-trans (N.≤-reflexive (cong (2 ^_) (cong suc (N.+-suc n n))))
  (N.≤-trans (N.≤-reflexive (sym (N.*-assoc 2 2 (2 ^ (n + n)))))
  (N.≤-trans (N.*-monoʳ-≤ 4 (balanced n))
  (N.≤-trans (N.≤-reflexive (step n))
    (N.*-monoˡ-≤ (choose (suc n + suc n) (suc n)) (N.n≤1+n (suc n + suc n))))))
