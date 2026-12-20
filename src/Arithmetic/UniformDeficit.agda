{-# OPTIONS --safe --without-K #-}
-- Pure arithmetic core of the two-site comparison, Eto, Proposition 5.5:
-- trading a uniform shortfall h in the exponent count against a uniform
-- deficit ρ in the valuation, subject to the budget inequality D ρ ≤ h R.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
module Arithmetic.UniformDeficit where

open import Data.Nat.Base using (ℕ; _*_; _∸_; _≤_; z≤n)
import Data.Nat.Properties as N
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All; map)
open import Relation.Binary.PropositionalEquality using (sym; subst; cong)

-- The budget inequality D ρ ≤ h R alone forces the deficit bound; no
-- positivity assumption on D is needed. (Eto states the result for D > 0,
-- h ≤ D; both hold automatically once D ρ ≤ h R is read as the single
-- hypothesis, since ∸-monoʳ-≤ below only uses D ρ ≤ h R.)
uniform-deficit : ∀ D h R ρ → D * ρ ≤ h * R → (D ∸ h) * R ≤ D * (R ∸ ρ)
uniform-deficit D h R ρ hyp =
  subst (_≤ D * (R ∸ ρ)) (sym (N.*-distribʳ-∸ R D h))
    (subst (D * R ∸ h * R ≤_) (sym (N.*-distribˡ-∸ D R ρ))
      (N.∸-monoʳ-≤ (D * R) hyp))

-- Edge case ρ = 0: no valuation is lost, so the bound reduces to the
-- shortfall-only estimate (D ∸ h) R ≤ D R. The budget hypothesis holds
-- trivially since D * 0 ≡ 0.
uniform-deficit-ρ≡0 : ∀ D h R → (D ∸ h) * R ≤ D * R
uniform-deficit-ρ≡0 D h R =
  uniform-deficit D h R 0 (subst (_≤ h * R) (sym (N.*-zeroʳ D)) z≤n)

-- Edge case h = D: the exponent count is exhausted, so the left side
-- vanishes and the bound holds unconditionally, for any ρ.
uniform-deficit-h≡D : ∀ D R ρ → (D ∸ D) * R ≤ D * (R ∸ ρ)
uniform-deficit-h≡D D R ρ =
  subst (_≤ D * (R ∸ ρ)) (sym (cong (_* R) (N.n∸n≡0 D))) z≤n

-- Lift to a list of error sites, e.g. the primes qs of a PrimeBudget list:
-- given the budget inequality at every q, the deficit bound holds at every q.
uniform-deficit-list : ∀ {a} {A : Set a} {qs : List A} D (h ρ : A → ℕ) R →
  All (λ q → D * ρ q ≤ h q * R) qs →
  All (λ q → (D ∸ h q) * R ≤ D * (R ∸ ρ q)) qs
uniform-deficit-list D h ρ R = map (λ {q} hyp → uniform-deficit D (h q) R (ρ q) hyp)
