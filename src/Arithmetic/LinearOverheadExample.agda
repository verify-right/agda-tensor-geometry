{-# OPTIONS --safe --without-K #-}
module Arithmetic.LinearOverheadExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (trans; sym)
open import Arithmetic.LinearOverhead N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤

open import Algebra.Properties.CommutativeMonoid.Mult N.+-0-commutativeMonoid using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

repeat : ∀ k a → k * a ≡ k × a
repeat zero a = refl
repeat (suc k) a = cong (a +_) (repeat k a)

observation : ∀ k a b d → k × a ≤ k × b + d → k * a ≤ k * b + d
observation k a b d bound rewrite repeat k a | repeat k b = bound

-- For integer counts, d+1 repetitions expose even a one-unit gap.
counts : Archimedean
counts a b d bound = N.≮⇒≥ λ gap →
  N.<⇒≱ (N.+-monoʳ-< (suc d * b) (N.n<1+n d))
    (N.≤-trans (N.≤-reflexive (sym (trans (N.*-suc (suc d) b)
      (N.+-comm (suc d) (suc d * b)))))
      (N.≤-trans (N.*-monoʳ-≤ (suc d) gap) (observation (suc d) a b d (bound d))))

-- Example of a non-logarithmic charge. A singleton is free and every
-- larger alphabet costs one unit regardless of its size.
charge : ℕ → ℕ
charge zero = 0
charge (suc _) = 1

groups : Grouping charge
groups {zero} _ _ _ = z≤n
groups {suc n} zero zero (s≤s ())
groups {suc n} zero (suc _) _ = s≤s z≤n
groups {suc n} (suc _) _ _ = s≤s z≤n

-- With three extra labels per repetition, the proof needs only a
-- finite observation at a computable repetition count.
compare : ∀ a b → (∀ k → k * a ≤ k * b + charge (k * 3)) → a ≤ b
compare a b h = Cost.eliminate charge groups counts 3 a b step
  where
  step : ∀ k → k × a ≤ k × b + charge (k * 3)
  step k rewrite sym (repeat k a) | sym (repeat k b) = h k

eight-letters : suc (bits 3) ≡ 8
eight-letters = refl

two-units : 2 ≤ 2
two-units = compare 2 2 (λ k → N.m≤m+n (k * 2) (charge (k * 3)))
