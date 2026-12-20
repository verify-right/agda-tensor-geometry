{-# OPTIONS --safe --without-K #-}
-- Order properties of the prime budget from Arithmetic.PrimeBudget, used to
-- compare the two-site bound of Eto, Proposition 5.5, across exponent choices.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
module Arithmetic.BudgetOrder where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _≤_; NonZero)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_; ∣⇒≤; 1∣_; *-pres-∣; n≤o⇒m^n∣m^o)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Arithmetic.PrimeBudget using (base; budget)

-- Pointwise bounding the exponent list bounds the budget by divisibility,
-- hence (once the target is positive) by the usual order on ℕ.
budget-mono-∣ : ∀ qs {e e' : ℕ → ℕ} → (∀ q → e q ≤ e' q) → budget e qs ∣ budget e' qs
budget-mono-∣ [] _ = 1∣ _
budget-mono-∣ (q ∷ qs) {e} {e'} h =
  *-pres-∣ (n≤o⇒m^n∣m^o (base q) (h q)) (budget-mono-∣ qs h)

-- budget e qs is a product of positive factors, regardless of primality.
budget-nonzero : ∀ e qs → NonZero (budget e qs)
budget-nonzero e [] = _
budget-nonzero e (q ∷ qs) =
  N.m*n≢0 (base q ^ e q) (budget e qs)
    {{N.m^n≢0 (base q) (e q)}} {{budget-nonzero e qs}}

budget-mono-≤ : ∀ qs {e e' : ℕ → ℕ} → (∀ q → e q ≤ e' q) → budget e qs ≤ budget e' qs
budget-mono-≤ qs {e} {e'} h =
  ∣⇒≤ {{budget-nonzero e' qs}} (budget-mono-∣ qs h)

-- Scaling every exponent by a common factor t raises the budget to the t-th power.
budget-scale : ∀ (e : ℕ → ℕ) qs t → budget (λ q → e q * t) qs ≡ budget e qs ^ t
budget-scale e [] t = sym (N.^-zeroˡ t)
budget-scale e (q ∷ qs) t = trans
  (cong (base q ^ (e q * t) *_) (budget-scale e qs t))
  (trans (cong (_* budget e qs ^ t) (sym (N.^-*-assoc (base q) (e q) t)))
    (sym (N.^-distribʳ-* t (base q ^ e q) (budget e qs))))
