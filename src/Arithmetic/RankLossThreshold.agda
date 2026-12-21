{-# OPTIONS --safe --without-K #-}
-- Explicit threshold carrying a uniform relative bound into Eto's Proposition 5.5.
--
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
--
-- Hypothesis, at every prime of the list: b^k · ρ q ≤ a^k · R, with R the
-- positive rank power r ^ suc k used by Arithmetic.RankLossBudget.
-- Arithmetic.GeometricRankGap.power-dominance-threshold says that once
-- k ≥ D · a, with 0 < a < b and h > 0, one has D · a^k ≤ h · b^k.
-- Multiplying and cancelling the positive power b^k yields
--   D · ρ q ≤ h · R
-- at every listed prime. That is the deficit hypothesis of
-- rank-loss-budget. The call to rank-loss-budget is the only use of the
-- energy; this file does not convert a price into a rank.
--
-- The comparison D · ρ ≤ h · R does not use h < D. The bundled statement
-- assumes 0 < h < D so that the reflected exponent 2 · (D ∸ h) is positive.
module Arithmetic.RankLossThreshold where

open import Data.Nat.Base
  using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; _<_; z≤n; s≤s; NonZero; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (∣_∣)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; sym; trans; cong)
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
open import Arithmetic.RankLossBudget using (rank-loss-budget)

-- D · ρ · b^k ≤ h · R · b^k, hence D · ρ ≤ h · R after cancelling b^k.
relative-rank : ∀ D h a b k ρ R
  {0<a : 0 < a} {a<b : a < b} {0<h : NonZero h} →
  D * a ≤ k →
  b ^ k * ρ ≤ a ^ k * R →
  D * ρ ≤ h * R
relative-rank D h a b k ρ R {0<a} {a<b} {0<h} Dk≤k hyp =
  NP.*-cancelʳ-≤ (D * ρ) (h * R) (b ^ k) {{>-nonZero (NP.m^n>0 b {{>-nonZero 0<b}} k)}}
    (NP.≤-trans (NP.≤-reflexive (left D ρ (b ^ k)))
      (NP.≤-trans (NP.*-monoʳ-≤ D hyp)
        (NP.≤-trans (NP.≤-reflexive (mid D (a ^ k) R))
          (NP.≤-trans (NP.*-monoˡ-≤ R (power-dominance-threshold D h a b k {0<a} {a<b} {0<h} Dk≤k))
            (NP.≤-reflexive (right h R (b ^ k)))))))
  where
  0<b : 0 < b
  0<b = NP.<-trans 0<a a<b
  left : ∀ D ρ bk → D * ρ * bk ≡ D * (bk * ρ)
  left D ρ bk = PE.trans (NP.*-assoc D ρ bk) (PE.cong (D *_) (NP.*-comm ρ bk))
  mid : ∀ D ak R → D * (ak * R) ≡ D * ak * R
  mid D ak R = PE.sym (NP.*-assoc D ak R)
  right : ∀ h R bk → h * bk * R ≡ h * R * bk
  right h R bk =
    PE.trans (NP.*-assoc h bk R)
      (PE.trans (PE.cong (h *_) (NP.*-comm bk R)) (PE.sym (NP.*-assoc h R bk)))

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)

  -- 0 < h < D, k ≥ D · a, and b^k · ρ q ≤ a^k · R at every listed prime.
  -- h < D is the range in which the reflected exponent 2 · (D ∸ h) is positive.
  rank-loss-threshold : 1 ≤ r → ∀ k (sk : Result (power (suc k) X))
    {qs} (e ρ : ℕ → ℕ) (D h a b : ℕ) →
    0 < h → h < D → 0 < a → a < b → D * a ≤ k →
    Primes qs → Unique qs →
    All (λ q → b ^ k * ρ q ≤ a ^ k * r ^ suc k) qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
  rank-loss-threshold r≥1 k sk {qs} e ρ D h a b 0<h h<D 0<a a<b Dk≤k ps us bound approx =
    rank-loss-budget s r≥1 k sk e ρ D h ps us deficit approx
    where
    R = r ^ suc k
    positive-gap : 0 < D ∸ h
    positive-gap = NP.m<n⇒0<n∸m h<D
    instance
      nz-h : NonZero h
      nz-h = >-nonZero 0<h
    deficit : All (λ q → D * ρ q ≤ h * R) qs
    deficit = map (λ {q} ineq →
      relative-rank D h a b k (ρ q) R {0<a} {a<b} {nz-h} Dk≤k ineq) bound
