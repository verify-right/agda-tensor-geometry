{-# OPTIONS --safe --without-K #-}
-- p = 3, m = 2, L = 2: x = (4, 8, 5) and y = (1, 2, 0) agree mod 3 in the first two coordinates,
-- and w₂(x) − w₂(y) is divisible by 9.
module Arithmetic.GhostFactorisationExample where

open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Base
open import Data.Integer.Base using (ℤ; +_; _-_)
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.GhostLift using (ghost)
open import Arithmetic.GhostFactorisation
open import Arithmetic.DiagonalNecessity using (pw)

x y : ℕ → ℤ
x 0 = + 4
x 1 = + 8
x _ = + 5
y 0 = + 1
y 1 = + 2
y _ = + 0

_ : ghost 3 2 x - ghost 3 2 y ≡ + 263700
_ = refl

-- 263700 = 9 · 29300
_ : pw 3 2 ∣ (ghost 3 2 x - ghost 3 2 y)
_ = ghost-residue-invariant 2 2 2 x y (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s Data.Nat.Base.z≤n))
      (λ { 0 _ → refl ; 1 _ → refl ; (suc (suc i)) (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s ())) })
