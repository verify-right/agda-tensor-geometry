{-# OPTIONS --safe --without-K #-}
-- Geometric rank decay gives an eventually small ratio, uniformly in the prime.
--
-- Eto, Proposition 5.5, proves that a nonzero Y with rk Y / R ≤ exp (-m (F X - s) / d)
-- has rank ratio tending to 0 independently of the prime.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
-- The finite form below replaces the exponential by a rational decay factor
-- a / b with 0 < a < b: the hypothesis at exponent k is
--
--   b^k · ρ ≤ a^k · R,            ρ = rank of the approximant, R = rank power.
--
-- It does not mention the prime, so the conclusions hold at every prime with
-- the same threshold.
--
--   decay-ratio     for u > 0 and k ≥ v · a:  v · ρ ≤ u · R, that is, the ratio
--                   ρ / R is at most u / v. This is the statement "ρ / R tends
--                   to 0": every target u / v is reached from k = v · a on.
--   rank-loss-decay the same hypothesis through Arithmetic.UniformRankRatio.
--                   rank-loss-uniform with the uniform ratio a^k / b^k, in place
--                   of the direct route of Arithmetic.RankLossThreshold.
--
-- For decay-ratio the threshold k ≥ v · a is explicit and needs no real analysis;
-- it is Arithmetic.GeometricRankGap.power-dominance-threshold.
module Arithmetic.RankDecayRatio where

open import Data.Nat.Base
  using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; _<_; NonZero; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (∣_∣)
open import Data.List.Relation.Unary.All using (All; universal)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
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
open import Arithmetic.GeometricRankGap using (power-dominance-threshold)
open import Arithmetic.RankLossThreshold using (relative-rank)
open import Arithmetic.UniformRankRatio using (rank-loss-uniform)

-- b^k · ρ ≤ a^k · R and k ≥ v · a give v · ρ ≤ u · R.
decay-ratio : ∀ v u a b k ρ R → 0 < a → a < b → 0 < u → v * a ≤ k →
  b ^ k * ρ ≤ a ^ k * R → v * ρ ≤ u * R
decay-ratio v u a b k ρ R 0<a a<b 0<u va≤k hyp =
  relative-rank v u a b k ρ R {0<a} {a<b} {>-nonZero 0<u} va≤k hyp

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)

  -- The decay hypothesis at every q, through the uniform ratio a^k / b^k.
  rank-loss-decay : 1 ≤ r → (a b D h : ℕ) → 0 < a → a < b → 0 < h →
    ∀ k → D * a ≤ k → ∀ (sk : Result (power (suc k) X)) {qs}
    (e ρ : ℕ → ℕ) → (∀ q → b ^ k * ρ q ≤ a ^ k * r ^ suc k) →
    Primes qs → Unique qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
  rank-loss-decay r≥1 a b D h 0<a a<b 0<h k Dk≤k sk {qs} e ρ decay ps us approx =
    rank-loss-uniform s r≥1 k sk e ρ D h (a ^ k) (b ^ k) (NP.m^n>0 b {{>-nonZero (NP.<-trans 0<a a<b)}} k)
      (power-dominance-threshold D h a b k {0<a} {a<b} {>-nonZero 0<h} Dk≤k)
      ps us
      (universal (λ q → NP.≤-trans (NP.≤-reflexive (NP.*-comm (ρ q) (b ^ k))) (decay q)) qs)
      approx
