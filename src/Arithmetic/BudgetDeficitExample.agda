{-# OPTIONS --safe --without-K #-}
-- Executable check of Arithmetic.BudgetDeficit.budget-deficit on a small
-- two-prime budget, qs = 0 ∷ 1 ∷ [] (bases 2, 3).
module Arithmetic.BudgetDeficitExample where

open import Data.Nat.Base using (ℕ; _*_; _^_; _∸_; _≤_; z≤n; s≤s)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.PrimeBudget using (budget)
open import Arithmetic.BudgetDeficit using (budget-deficit)

qs : List ℕ
qs = 0 ∷ 1 ∷ []

e ρ : ℕ → ℕ
e 0 = 2
e 1 = 1
e _ = 0
ρ 0 = 1
ρ 1 = 0
ρ _ = 0

D h R : ℕ
D = 3
h = 1
R = 4

-- D * ρ q ≤ h * R at both listed primes: 3*1=3 ≤ 1*4=4, and 3*0=0 ≤ 4.
hyp : All (λ q → D * ρ q ≤ h * R) qs
hyp = s≤s (s≤s (s≤s z≤n)) ∷ z≤n ∷ []

result : budget e qs ^ ((D ∸ h) * R) ≤ budget (λ q → e q * (R ∸ ρ q)) qs ^ D
result = budget-deficit e ρ D h R hyp

-- budget e qs = 2^2 * 3^1 = 12; (D-h)*R = 2*4 = 8, so the left side is 12^8.
-- budget (λ q → e q*(R-ρ q)) qs = 2^(2*3) * 3^(1*4) = 2^6 * 3^4 = 5184; D = 3.
_ : budget e qs ≡ 12
_ = refl

_ : budget (λ q → e q * (R ∸ ρ q)) qs ≡ 5184
_ = refl
