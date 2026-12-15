{-# OPTIONS --safe --without-K #-}
-- p = 2. With L = 2 ≤ m+1 = 2, the ghost w₁(x) = x₀² + 2·x₁ modulo 4 depends only on (x₀, x₁) modulo 2:
-- x = (1, 0) and y = (3, 2) agree modulo 2, and w₁(x) − w₁(y) = 1 − 13 = −12 is divisible by 4.
-- The hypothesis L ≤ m+1 is needed: w₀(x) = x₀ gives 1 − 3 = −2, not divisible by 4 (m = 0 < L − 1 = 1).
module Arithmetic.GhostLiftExample where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Integer.Divisibility.Signed using (_∣_; divides; _∣?_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.GhostLift

x y : ℕ → ℤ
x zero = + 1
x _ = + 0
y zero = + 3
y (suc zero) = + 2
y _ = + 0

agree : ∀ i → i <ₙ 2 → pw 2 1 ∣ (x i ℤ.- y i)
agree zero _ = divides -[1+ 0 ] refl
agree (suc zero) _ = divides -[1+ 0 ] refl
agree (suc (suc i)) (s≤s (s≤s ()))

-- w₁(x) − w₁(y) ≡ 0 (mod 4).
lift-holds : pw 2 2 ∣ (ghost 2 1 x ℤ.- ghost 2 1 y)
lift-holds = ghost-lift 1 1 2 x y (s≤s (s≤s z≤n)) agree

-- w₁(x) − w₁(y) = −12 = (−3)·4.
value : ghost 2 1 x ℤ.- ghost 2 1 y ≡ -[1+ 11 ]
value = refl

-- Without L ≤ m+1 the congruence fails.
needed : ¬ (pw 2 2 ∣ (ghost 2 0 x ℤ.- ghost 2 0 y))
needed = from-no ((+ 4) ∣? -[1+ 1 ])
