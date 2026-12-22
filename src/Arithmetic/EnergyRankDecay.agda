{-# OPTIONS --safe --without-K #-}
-- From an energy bound at two sites to the geometric rank decay hypothesis of
-- Arithmetic.RankDecayRatio.
--
-- Eto, Proposition 5.5 (https://hexagonmath.org/pdf/2612.04265v1#page=22):
-- at two sites a geometric functional is F = d · log rk (Theorem 3.12, page 15)
-- and F (X^⊗m) = m · F X (Theorem 3.5(a), page 10). The bound F Y ≤ m s < m F X
-- therefore reads
--
--   rk Y ≤ exp (m s / d) < rk X ^ m,      c = exp (s / d) < r = rk X.
--
-- The finite content is the rational form of that bound. Choose naturals
-- A, B > 0 with c ≤ A / B < r, that is A < B · r. Then
--
--   (E)   ρ · B^m ≤ A^m          (rk Y ≤ (A/B)^m)
--
-- and the ratio ρ / R, with R = r^m, satisfies (B r)^m · ρ ≤ A^m · R. This is the
-- decay hypothesis b^m ρ ≤ a^m R with a = A < b = B · r.
--
-- Only the passage from (E) to the decay form is formalized. The choice of A / B
-- from s and d, and the identification of rk Y with a power bound, use the real
-- functionals log and exp and are inputs, not derived here.
module Arithmetic.EnergyRankDecay where

open import Data.Nat.Base
  using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; _<_; z≤n; s≤s; NonZero; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (∣_∣)
open import Data.List.Relation.Unary.All using (All; universal)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong)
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
open import Arithmetic.RankDecayRatio using (rank-loss-decay)

-- ρ · B^m ≤ A^m gives (B · r)^m · ρ ≤ A^m · r^m.
energy-decay : ∀ A B r m ρ → ρ * B ^ m ≤ A ^ m → (B * r) ^ m * ρ ≤ A ^ m * r ^ m
energy-decay A B r m ρ hyp =
  NP.≤-trans (NP.≤-reflexive eq) (NP.*-monoˡ-≤ (r ^ m) hyp)
  where
  eq : (B * r) ^ m * ρ ≡ ρ * B ^ m * r ^ m
  eq = PE.trans (cong (_* ρ) (NP.^-distribʳ-* m B r))
    (PE.trans (NP.*-assoc (B ^ m) (r ^ m) ρ)
      (PE.trans (cong (B ^ m *_) (NP.*-comm (r ^ m) ρ))
        (PE.trans (PE.sym (NP.*-assoc (B ^ m) ρ (r ^ m)))
          (cong (_* r ^ m) (NP.*-comm (B ^ m) ρ)))))

-- With A ≤ B · r and B, r > 0, the exponent drops from suc k to k:
-- ρ · B^(suc k) ≤ A^(suc k) gives (B · r)^k · ρ ≤ A^k · r^(suc k).
-- This is the form b^k ρ ≤ a^k R, R = r^(suc k), of Arithmetic.RankDecayRatio.
energy-decay-pred : ∀ A B r k ρ → 0 < B → 0 < r → A ≤ B * r →
  ρ * B ^ suc k ≤ A ^ suc k → (B * r) ^ k * ρ ≤ A ^ k * r ^ suc k
energy-decay-pred A B r k ρ 0<B 0<r A≤Br hyp =
  NP.*-cancelʳ-≤ ((B * r) ^ k * ρ) (A ^ k * r ^ suc k) (B * r) {{>-nonZero (NP.*-mono-< 0<B 0<r)}}
    (NP.≤-trans (NP.≤-reflexive lhs)
      (NP.≤-trans (energy-decay A B r (suc k) ρ hyp)
        (NP.≤-trans (NP.≤-reflexive (rhs))
          (NP.*-monoʳ-≤ (A ^ k * r ^ suc k) A≤Br))))
  where
  lhs : (B * r) ^ k * ρ * (B * r) ≡ (B * r) ^ suc k * ρ
  lhs = PE.trans (NP.*-assoc ((B * r) ^ k) ρ (B * r))
    (PE.trans (cong ((B * r) ^ k *_) (NP.*-comm ρ (B * r)))
      (PE.trans (PE.sym (NP.*-assoc ((B * r) ^ k) (B * r) ρ))
        (cong (_* ρ) (NP.*-comm ((B * r) ^ k) (B * r)))))
  rhs : A ^ suc k * r ^ suc k ≡ A ^ k * r ^ suc k * A
  rhs = PE.trans (NP.*-assoc A (A ^ k) (r ^ suc k)) (NP.*-comm A (A ^ k * r ^ suc k))

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)

  -- The budget bound at the power suc k from a rank bound ρ q · B^(suc k) ≤ A^(suc k)
  -- at every prime, with 0 < A < B · r, 0 < B and k ≥ D · A.
  rank-loss-energy : 1 ≤ r → (A B D h : ℕ) → 0 < A → 0 < B → A < B * r → 0 < h →
    ∀ k → D * A ≤ k → ∀ (sk : Result (power (suc k) X)) {qs}
    (e ρ : ℕ → ℕ) → (∀ q → ρ q * B ^ suc k ≤ A ^ suc k) →
    Primes qs → Unique qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
  rank-loss-energy r≥1 A B D h 0<A 0<B A<Br 0<h k Dk≤k sk e ρ bound =
    rank-loss-decay s r≥1 A (B * r) D h 0<A A<Br 0<h k Dk≤k sk e ρ
      (λ q → energy-decay-pred A B r k (ρ q) 0<B r≥1 (NP.<⇒≤ A<Br) (bound q))
