{-# OPTIONS --safe --without-K #-}
-- Executable checks for Arithmetic.BudgetOrder, including the empty list.
module Arithmetic.BudgetOrderExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s; _^_; _*_)
import Data.Nat.Properties as N
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.PrimeBudget using (budget)
open import Arithmetic.BudgetOrder using (budget-mono-∣; budget-mono-≤; budget-scale)

-- The empty family of bases has budget 1, trivially monotone and invariant under scaling.
empty-budget : ∀ (e : ℕ → ℕ) → budget e [] ≡ 1
empty-budget e = refl

empty-mono-∣ : ∀ (e e' : ℕ → ℕ) (h : ∀ q → e q ≤ e' q) → budget e [] ≡ budget e' []
empty-mono-∣ e e' h = refl

empty-scale : ∀ (e : ℕ → ℕ) (t : ℕ) → budget (λ q → e q ^ 0) [] ≡ 1
empty-scale e t = refl

-- A one-site example with base 2 (q = 0): doubling the exponent list squares the budget.
one-site : ℕ → ℕ
one-site zero = 2
one-site (suc _) = 0

_ : budget (λ q → one-site q * 2) (0 ∷ []) ≡ budget one-site (0 ∷ []) ^ 2
_ = budget-scale one-site (0 ∷ []) 2

_ : budget one-site (0 ∷ []) ≤ budget (λ q → suc (one-site q)) (0 ∷ [])
_ = budget-mono-≤ (0 ∷ []) (λ q → N.n≤1+n (one-site q))
