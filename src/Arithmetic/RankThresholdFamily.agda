{-# OPTIONS --safe --without-K #-}
-- The family of thresholds obtained from Arithmetic.RankLossThreshold.rank-loss-threshold
-- by quantifying over the height h and exponent k that select a member.
--
-- Fix 0 < a < b and D. For every height h with 0 < h < D and every exponent
-- k with D · a ≤ k, rank-loss-threshold applies: a uniform pointwise bound
-- b^k · ρ q ≤ a^k · r^(suc k), holding at every member of a prime list,
-- yields the same budget conclusion. This module packages the choice of
-- (h , k) as data and replaces the per-prime hypothesis `All (…) qs` with a
-- hypothesis holding at every natural number q, transported to `All` over
-- the given list. No arithmetic internal to rank-loss-threshold is repeated.
module Arithmetic.RankThresholdFamily where

open import Data.Nat.Base
  using (ℕ; suc; _*_; _^_; _∸_; _≤_; _<_)
open import Data.Integer.Base using (∣_∣)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All; universal)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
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
open import Arithmetic.RankLossThreshold using (rank-loss-threshold)

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)

  -- The threshold family indexed by the selecting data (h , k): fixing
  -- 0 < a < b and D, every height 0 < h < D and every exponent D · a ≤ k
  -- gives a member satisfying the same budget conclusion as
  -- rank-loss-threshold, once the pointwise bound holds at every q rather
  -- than only at the listed primes.
  rank-threshold-family : 1 ≤ r → (a b D : ℕ) → 0 < a → a < b →
    ∀ h → 0 < h → h < D →
    ∀ k → D * a ≤ k → ∀ (sk : Result (power (suc k) X)) →
    ∀ {qs} (e ρ : ℕ → ℕ) →
    (∀ q → b ^ k * ρ q ≤ a ^ k * r ^ suc k) →
    Primes qs → Unique qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
  rank-threshold-family r≥1 a b D 0<a a<b h 0<h h<D k Dk≤k sk {qs} e ρ bound ps us approx =
    rank-loss-threshold s r≥1 k sk e ρ D h a b 0<h h<D 0<a a<b Dk≤k ps us
      (universal bound qs) approx
