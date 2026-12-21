{-# OPTIONS --safe --without-K #-}
-- Nonempty words on a finite alphabet.
--
-- B(s, n) = (n + 1)^s ∸ 1. The power (n + 1)^s counts words of length s,
-- including the empty word when s = 0, so the successor of B(s, n) is that
-- power. If 1 + n ≤ (1 + a)(1 + b), the same inequality holds with n, a and b
-- replaced by B(s, n), B(s, a) and B(s, b). The case s = 0 is the unit power.
--
-- This is the label count fed to LinearOverhead.Grouping. L n there charges
-- for n + 1 labels, so the argument of L is this predecessor.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_; z≤n; s≤s; NonZero; pred)
open import Data.Nat.Properties
  using (m^n≢0; suc-pred; ^-monoˡ-≤; ^-distribʳ-*; ≤-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

module Arithmetic.LabelPower where

-- Nonempty words of length s on an alphabet of n + 1 letters.
B : ℕ → ℕ → ℕ
B s n = suc n ^ s ∸ 1

private
  -- n ∸ 1 is the predecessor, including at zero.
  pred-minus : ∀ n → n ∸ 1 ≡ pred n
  pred-minus zero    = refl
  pred-minus (suc _) = refl

-- 1 + B(s, n) = (n + 1)^s. The power is never zero.
closed : ∀ s n → 1 + B s n ≡ suc n ^ s
closed s n =
  trans (cong suc (pred-minus (suc n ^ s)))
        (suc-pred (suc n ^ s) {{m^n≢0 (suc n) s}})

-- One use of the base inequality lifts it to every word length.
lift : ∀ s n a b → 1 + n ≤ (1 + a) * (1 + b) →
  1 + B s n ≤ (1 + B s a) * (1 + B s b)
lift s n a b hyp =
  subst (λ k → 1 + B s n ≤ k) powers
    (≤-trans (≤-reflexive (closed s n)) (^-monoˡ-≤ s hyp))
  where
  powers : (suc a * suc b) ^ s ≡ (1 + B s a) * (1 + B s b)
  powers = trans (^-distribʳ-* s (suc a) (suc b))
                 (cong₂ _*_ (sym (closed s a)) (sym (closed s b)))
