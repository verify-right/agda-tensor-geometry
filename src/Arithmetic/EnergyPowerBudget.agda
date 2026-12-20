{-# OPTIONS --safe --without-K #-}
-- Rank-free energy form of Eto, Proposition 5.5.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
--
-- SmithComparison.power-comparison bounds the squared budget together with a
-- leading factor (r ^ r) ^ exponent r k, the price of compressing X to its
-- Smith rank before taking the kth Kronecker power. For r ≥ 1 that factor is
-- at least 1, so it may be dropped: the budget alone is bounded by a power of
-- the absolute energy E = |energy X|. Writing R = r ^ k and using
-- Matrix.KroneckerDeterminantPower's exponent identity r * exponent r k
-- ≡ k * R for k ≥ 1, the bound takes the stated closed form E ^ (k * R),
-- with no leading rank factor retained.
module Arithmetic.EnergyPowerBudget where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; >-nonZero)
import Data.Nat.Properties as N
open import Data.Integer.Base using (∣_∣)
import Data.Integer.Properties as Z
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
private
  R = Z.+-*-commutativeRing
  S = CommutativeRing.commutativeSemiring R
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Matrix.Kronecker S using (power)
open import Matrix.KroneckerDeterminantPower R using (exponent)
open import Matrix.Frobenius S using (energy)
open import Integer.Smith using (Result)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.MinorPrimePower using (Approximant)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.SmithComparison using (power-comparison)

-- r * exponent r (suc k) ≡ suc k * r ^ suc k, the k ≥ 1 case of the exponent
-- identity underlying Matrix.KroneckerDeterminantPower.det-power.
private
  exponent-energy : ∀ r k → r * exponent r (suc k) ≡ suc k * r ^ suc k
  exponent-energy r k = trans (sym (N.*-assoc r (suc k) (r ^ k)))
    (trans (cong (_* r ^ k) (N.*-comm r (suc k)))
      (N.*-assoc (suc k) r (r ^ k)))

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r; d)

  -- Drop the leading rank factor from power-comparison: for r ≥ 1 and k ≥ 1
  -- the squared deficit budget alone is at most E ^ (k * R) with R = r ^ k,
  -- the exact determinant-exponent formula of KroneckerDeterminantPower.
  energy-power-budget : 1 ≤ r → ∀ k (sk : Result (power (suc k) X)) {qs}
    (e ρ : ℕ → ℕ) → Primes qs → Unique qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    let b = budget (λ q → e q * (r ^ suc k ∸ ρ q)) qs
    in b * b ≤ ∣ energy X ∣ ^ (suc k * r ^ suc k)
  energy-power-budget r≥1 k sk {qs} e ρ ps us hs =
    subst (b * b ≤_) (trans (N.^-*-assoc ∣ energy X ∣ r t) (cong (∣ energy X ∣ ^_) (exponent-energy r k)))
      (N.≤-trans (N.m≤n*m (b * b) ((r ^ r) ^ t) {{N.m^n≢0 (r ^ r) t {{N.m^n≢0 r r {{>-nonZero r≥1}}}}}})
        (power-comparison s (suc k) sk e ρ ps us hs))
    where
    t = exponent r (suc k)
    b = budget (λ q → e q * (r ^ suc k ∸ ρ q)) qs
