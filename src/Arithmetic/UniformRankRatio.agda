{-# OPTIONS --safe --without-K #-}
-- Uniform rank ratios and strict rank gaps as deficit hypotheses of
-- Arithmetic.RankLossBudget.rank-loss-budget.
--
-- Write R = r ^ suc k for the rank of the (suc k)-fold Kronecker power of X,
-- and ρ q for the rank of the approximant at the prime q. The deficit
-- hypothesis of rank-loss-budget is D · ρ q ≤ h · R.
--
-- Uniform ratio. If ρ q · b ≤ a · R with 0 < b, the ratio ρ q / R is at most
-- a / b, and D · a ≤ h · b gives D · ρ q ≤ h · R by cancelling b. The exponent
-- k does not occur: the ratio is a hypothesis about the pair (ρ q, R), for
-- every k.
--
-- Strict gap. ρ q < R at every listed prime is the case D = R, h = R ∸ 1: the
-- ratio (R - 1) / R is below one, but it tends to one as k grows when r ≥ 2.
-- This hypothesis at a single k gives only
--   budget e qs ^ 2 ≤ ∣ energy X ∣ ^ (R · suc k).
-- It does not give a uniform ratio. The geometric decay b^k · ρ q ≤ a^k · R of
-- Arithmetic.RankLossThreshold is a different, stronger hypothesis on a family
-- of powers.
module Arithmetic.UniformRankRatio where

open import Data.Nat.Base
  using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; _<_; z≤n; s≤s; NonZero; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (∣_∣)
open import Data.List.Relation.Unary.All using (All; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; cong)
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
open import Arithmetic.RankLossBudget using (rank-loss-budget)

-- ρ · b ≤ a · R and D · a ≤ h · b give D · ρ ≤ h · R, for 0 < b.
uniform-ratio-deficit : ∀ D h a b ρ R → 0 < b →
  D * a ≤ h * b → ρ * b ≤ a * R → D * ρ ≤ h * R
uniform-ratio-deficit D h a b ρ R 0<b Da≤hb ρb≤aR =
  NP.*-cancelʳ-≤ (D * ρ) (h * R) b {{>-nonZero 0<b}}
    (NP.≤-trans (NP.≤-reflexive (lhs D ρ b))
      (NP.≤-trans (NP.*-monoʳ-≤ D ρb≤aR)
        (NP.≤-trans (NP.≤-reflexive (PE.sym (NP.*-assoc D a R)))
          (NP.≤-trans (NP.*-monoˡ-≤ R Da≤hb)
            (NP.≤-reflexive (rhs h b R))))))
  where
  lhs : ∀ D ρ b → D * ρ * b ≡ D * (ρ * b)
  lhs D ρ b = NP.*-assoc D ρ b
  rhs : ∀ h b R → h * b * R ≡ h * R * b
  rhs h b R =
    PE.trans (NP.*-assoc h b R)
      (PE.trans (cong (h *_) (NP.*-comm b R)) (PE.sym (NP.*-assoc h R b)))

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)

  -- A uniform rank ratio ρ q / r^(suc k) ≤ a / b at every listed prime, with
  -- D · a ≤ h · b, gives the budget bound at the single power suc k.
  rank-loss-uniform : 1 ≤ r → ∀ k (sk : Result (power (suc k) X)) {qs}
    (e ρ : ℕ → ℕ) (D h a b : ℕ) → 0 < b → D * a ≤ h * b →
    Primes qs → Unique qs →
    All (λ q → ρ q * b ≤ a * r ^ suc k) qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
  rank-loss-uniform r≥1 k sk e ρ D h a b 0<b Da≤hb ps us ratio approx =
    rank-loss-budget s r≥1 k sk e ρ D h ps us
      (map (λ {q} ineq → uniform-ratio-deficit D h a b (ρ q) (r ^ suc k) 0<b Da≤hb ineq) ratio)
      approx

  -- A strict gap ρ q < r^(suc k) at every listed prime: D = R, h = R ∸ 1.
  rank-loss-strict-gap : 1 ≤ r → ∀ k (sk : Result (power (suc k) X)) {qs}
    (e ρ : ℕ → ℕ) → Primes qs → Unique qs →
    All (λ q → ρ q < r ^ suc k) qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget e qs ^ 2 ≤ ∣ energy X ∣ ^ (r ^ suc k * suc k)
  rank-loss-strict-gap r≥1 k sk {qs} e ρ ps us gap approx =
    PE.subst (λ z → budget e qs ^ z ≤ ∣ energy X ∣ ^ (R * suc k))
      (NP.*-identityʳ 2)
      (PE.subst (λ z → budget e qs ^ (2 * z) ≤ ∣ energy X ∣ ^ (R * suc k)) d≡1
        (rank-loss-budget s r≥1 k sk e ρ R (R ∸ 1) ps us deficit approx))
    where
    R = r ^ suc k
    0<R : 0 < R
    0<R = NP.m^n>0 r {{>-nonZero r≥1}} (suc k)
    d≡1 : R ∸ (R ∸ 1) ≡ 1
    d≡1 = NP.m∸[m∸n]≡n 0<R
    deficit : All (λ q → R * ρ q ≤ (R ∸ 1) * R) qs
    deficit = map (λ {q} g → NP.≤-trans (NP.≤-reflexive (NP.*-comm R (ρ q)))
      (NP.*-monoˡ-≤ R (NP.<⇒≤pred g))) gap
