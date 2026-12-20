{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionShiftBoundsExample where

-- Computed checks for Arithmetic.FermionShiftBounds.

open import Arithmetic.FermionShiftBounds
open import Data.Empty using (⊥)
open import Data.Integer.Base
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation using (¬_)

-- E = 0, H = 1, s = 1: the reverse cutoff E + H − 2s is −1.
_ : + 0 + + 1 - + 2 * + 1 ≡ -[1+ 0 ]
_ = refl

-- Hence no intermediate state, of any weight w, occurs on the reverse
-- channel, whatever the multiplier order L.
reverse-E0-H1-s1 : ∀ {e u L a} (w : ℕ) → e ℕ.≤ 0 → u ℕ.≤ 1 → a ℕ.≤ L →
  + w ≡ + e + + u + + 2 * (- + 1 - + 1 - + L + + a) → ⊥
reverse-E0-H1-s1 w e≤0 u≤1 a≤L w≡ = reverse-empty (+ 1) w e≤0 u≤1 a≤L w≡ -<+

-- Truncating −1 to 0 would admit the vacuum: weight 0 fits under 0 but
-- not under −1.
_ : + 0 ≤ + 0
_ = +≤+ z≤n

_ : ¬ (+ 0 ≤ -[1+ 0 ])
_ = λ ()

-- With L = 0 the largest reverse weight, at e = 0, u = 1, a = 0, is
-- 1 + 2(−2) = −3. It attains the sharp bound (E + H − 2s) − 2 = −3.
_ : + 0 + + 1 + + 2 * (- + 1 - + 1 - + 0 + + 0) ≡ -[1+ 2 ]
_ = refl

-- The saving of 2 matters: at E = 0, H = 1, s = 0 the reverse cutoff is
-- 1 ≥ 0, yet no intermediate state occurs.
_ : + 0 + + 1 - + 2 * + 0 ≡ + 1
_ = refl

reverse-E0-H1-s0 : ∀ {e u L a} (w : ℕ) → e ℕ.≤ 0 → u ℕ.≤ 1 → a ℕ.≤ L →
  + w ≡ + e + + u + + 2 * (- + 0 - + 1 - + L + + a) → ⊥
reverse-E0-H1-s0 w e≤0 u≤1 a≤L w≡ =
  reverse-empty-sharp (+ 0) w e≤0 u≤1 a≤L w≡ (+<+ (s≤s (s≤s z≤n)))

-- The forward bound is attained: e = 0, v = 1, a = 0, s = 1 gives
-- weight 3 = E + H + 2s.
_ : + 0 + + 1 + + 2 * (+ 1 - + 0) ≡ + 0 + + 1 + + 2 * + 1
_ = refl
