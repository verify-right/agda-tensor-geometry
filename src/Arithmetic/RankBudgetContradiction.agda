{-# OPTIONS --safe --without-K #-}
-- A witnessed failure of the approximant hypothesis of
-- Arithmetic.RankThresholdFamily.rank-threshold-family, or a witnessed
-- failure of its budget conclusion, excludes the corresponding `All`
-- hypothesis `All (λ q → Approximant sk q (e q) (ρ q)) qs`.
--
-- No arithmetic internal to rank-threshold-family or rank-loss-threshold is
-- repeated: both exclusions are direct applications of `All` elimination
-- (`All.lookup`) and of contraposition.
module Arithmetic.RankBudgetContradiction where

open import Data.Nat.Base using (ℕ; suc; _*_; _^_; _∸_; _≤_; _<_)
open import Data.Integer.Base using (∣_∣)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ℤP
private
  Zring = ℤP.+-*-commutativeRing
open import Matrix.Base (CommutativeRing.semiring Zring) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Zring) using (power)
open import Matrix.Frobenius (CommutativeRing.commutativeSemiring Zring) using (energy)
open import Integer.Smith using (Result)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.MinorPrimePower using (Approximant)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.RankThresholdFamily using (rank-threshold-family)

module _ {m n} {X : Matrix m n} (s : Result X) where

  -- A witnessed failure of the approximant hypothesis at one listed prime
  -- excludes the `All` hypothesis over the whole list. By `All` elimination
  -- (`All.lookup`), any proof of `All` would supply an approximant at q0,
  -- contradicting the witness. No other prime is inspected.
  witnessed-failure-excludes-approximants :
    ∀ {qs} (e ρ : ℕ → ℕ) {q0} → q0 ∈ qs →
    ¬ Approximant s q0 (e q0) (ρ q0) →
    ¬ All (λ q → Approximant s q (e q) (ρ q)) qs
  witnessed-failure-excludes-approximants e ρ q0∈qs ¬apx all =
    ¬apx (All.lookup all q0∈qs)

  -- If the other hypotheses of rank-threshold-family hold but its budget
  -- conclusion fails, the excluded hypothesis is the approximant list: the
  -- listed hypotheses, including `All` of the approximants, cannot all hold.
  budget-failure-excludes-approximants :
    1 ≤ Certificate.r s → (a b D : ℕ) → 0 < a → a < b →
    ∀ h → 0 < h → h < D →
    ∀ k → D * a ≤ k → (sk : Result (power (suc k) X)) →
    ∀ {qs} (e ρ : ℕ → ℕ) →
    (∀ q → b ^ k * ρ q ≤ a ^ k * (Certificate.r s) ^ suc k) →
    Primes qs → Unique qs →
    ¬ (budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)) →
    ¬ All (λ q → Approximant sk q (e q) (ρ q)) qs
  budget-failure-excludes-approximants r≥1 a b D 0<a a<b h 0<h h<D k Dk≤k sk e ρ bound ps us ¬concl approx =
    ¬concl (rank-threshold-family s r≥1 a b D 0<a a<b h 0<h h<D k Dk≤k sk e ρ bound ps us approx)
