{-# OPTIONS --safe --without-K #-}
-- Combine BudgetOrder's monotonicity and scaling with UniformDeficit's
-- pointwise deficit bound, for the two-site comparison of Eto, Proposition
-- 5.5: trading a uniform shortfall h against a per-prime deficit ρ, under
-- the relative rank bound D * ρ q ≤ h * R at every listed prime q.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
module Arithmetic.BudgetDeficit where

open import Data.Nat.Base using (ℕ; _*_; _^_; _∸_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_; 1∣_; ∣⇒≤; *-pres-∣; n≤o⇒m^n∣m^o)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; subst)
open import Arithmetic.PrimeBudget using (base; budget)
open import Arithmetic.BudgetOrder using (budget-nonzero; budget-scale)
open import Arithmetic.UniformDeficit using (uniform-deficit)

private
  -- Pointwise monotonicity of budget under an All-indexed exponent bound:
  -- the same content as BudgetOrder.budget-mono-∣/≤, but only requiring
  -- the bound at the listed primes, matching UniformDeficit's All-shaped
  -- conclusion rather than a bound universally quantified over all q.
  budget-mono-∣-all : ∀ {qs : List ℕ} (e e' : ℕ → ℕ) →
    All (λ q → e q ≤ e' q) qs → budget e qs ∣ budget e' qs
  budget-mono-∣-all e e' [] = 1∣ _
  budget-mono-∣-all e e' (h ∷ hs) =
    *-pres-∣ (n≤o⇒m^n∣m^o (base _) h) (budget-mono-∣-all e e' hs)

  budget-mono-≤-all : ∀ {qs : List ℕ} (e e' : ℕ → ℕ) →
    All (λ q → e q ≤ e' q) qs → budget e qs ≤ budget e' qs
  budget-mono-≤-all {qs} e e' h =
    ∣⇒≤ {{budget-nonzero e' qs}} (budget-mono-∣-all e e' h)

  -- Rearranging e * (D * X) into (e * X) * D, to match the shape that
  -- budget-scale expects on each side of the comparison.
  rearrange : ∀ e D X → e * (D * X) ≡ (e * X) * D
  rearrange e D X = trans (sym (N.*-assoc e D X))
    (trans (cong (_* X) (N.*-comm e D))
      (trans (N.*-assoc D e X) (N.*-comm D (e * X))))

  -- Scale a deficit bound (D ∸ h) * R ≤ D * X by e, and rearrange the
  -- right side so budget-scale can be applied with exponent D.
  scale-deficit : ∀ e D h R X → (D ∸ h) * R ≤ D * X →
    e * ((D ∸ h) * R) ≤ (e * X) * D
  scale-deficit e D h R X bound =
    subst (e * ((D ∸ h) * R) ≤_) (rearrange e D X) (N.*-monoʳ-≤ e bound)

-- Eto, Proposition 5.5 (two-site comparison), budget form: under the
-- relative rank bound D * ρ q ≤ h * R at every listed prime q, the budget
-- B = budget e qs raised to the shortfall exponent (D − h) R is at most
-- the D-th power of the budget with each exponent discounted by the
-- per-prime deficit ρ. Same e and prime list qs on both sides.
budget-deficit : ∀ {qs : List ℕ} (e ρ : ℕ → ℕ) D h R →
  All (λ q → D * ρ q ≤ h * R) qs →
  budget e qs ^ ((D ∸ h) * R) ≤ budget (λ q → e q * (R ∸ ρ q)) qs ^ D
budget-deficit {qs} e ρ D h R hyp =
  subst (_≤ budget (λ q → e q * (R ∸ ρ q)) qs ^ D)
    (budget-scale e qs ((D ∸ h) * R))
    (subst (budget (λ q → e q * ((D ∸ h) * R)) qs ≤_)
      (budget-scale (λ q → e q * (R ∸ ρ q)) qs D)
      (budget-mono-≤-all _ _ pointwise))
  where
  pointwise : All (λ q → e q * ((D ∸ h) * R) ≤ (e q * (R ∸ ρ q)) * D) qs
  pointwise = map (λ {q} hq →
    scale-deficit (e q) D h R (R ∸ ρ q) (uniform-deficit D h R (ρ q) hq)) hyp
