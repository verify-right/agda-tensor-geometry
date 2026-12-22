{-# OPTIONS --safe --without-K #-}
-- Rational certificates replace exp and log in Arithmetic.EnergyRankDecay.
--
-- Eto, Proposition 5.5 (https://hexagonmath.org/pdf/2612.04265v1#page=22):
-- at two sites F = d · log rk (Theorem 3.12, page 15) and F (X^⊗m) = m · F X
-- (Theorem 3.5(a), page 10). The energy bound is F Y ≤ m s < m F X.
--
-- A rational certificate for the threshold s is a pair of naturals (A, B) with
--
--   exp (s / d) ≤ A / B < r = rk X.
--
-- Then F Y ≤ m s ≤ d · log ((A / B)^m), and since F = d · log rk is an order
-- embedding of ranks (multiplicative, ≤) into the price order, the comparison
-- is the integer power inequality
--
--   (ρ · B^m)^d ≤ (A^m)^d,       ρ = rk Y,
--
-- (for a rational d = p / q multiply F by q: the exponent is p and q cancels).
-- The d-th power on ℕ reflects ≤, so ρ · B^m ≤ A^m, the input of
-- Arithmetic.EnergyRankDecay. No logarithm or exponential occurs.
--
-- The only real-number fact left is the existence of (A, B) for a given real s
-- with exp (s / d) < r: density of ℚ. When s is given by a rational upper bound
-- c̄ = p / q of exp (s / d) with p < q · r, the certificate is (p, q).
-- The certificate is sufficient, not necessary: A / B may exceed exp (s / d).
module Arithmetic.EnergyCertificate where

open import Data.Nat.Base
  using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; _<_; z≤n; s≤s; NonZero; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong; sym; trans)
open import Data.Integer.Base using (∣_∣)
open import Data.List.Relation.Unary.All using (All; universal)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.Integer.Properties as ℤP
open import Algebra.Bundles using (CommutativeRing)
private
  Zring = ℤP.+-*-commutativeRing
open import Matrix.Base (CommutativeRing.semiring Zring) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Zring) using (power)
open import Matrix.Frobenius (CommutativeRing.commutativeSemiring Zring) using (energy)
open import Integer.Smith using (Result)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.MinorPrimePower using (Approximant)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.EnergyRankDecay using (rank-loss-energy)

-- 0 < A / B < r.
record RationalCertificate (r : ℕ) : Set where
  constructor cert
  field
    A B : ℕ
    0<A : 0 < A
    0<B : 0 < B
    A<Br : A < B * r

-- A rational upper bound p / q < r of exp (s / d) is a certificate.
from-bound : ∀ {r} p q → 0 < p → 0 < q → p < q * r → RationalCertificate r
from-bound p q 0<p 0<q p<qr = cert p q 0<p 0<q p<qr

-- The d-th power reflects ≤ on ℕ, d > 0.
pow-reflect : ∀ d x y → 0 < d → x ^ d ≤ y ^ d → x ≤ y
pow-reflect d x y 0<d h = go (NP.≤-<-connex x y)
  where
  go : x ≤ y ⊎ y < x → x ≤ y
  go (inj₁ x≤y) = x≤y
  go (inj₂ y<x) = ⊥-elim (NP.<⇒≱ (NP.^-monoˡ-< d {{>-nonZero 0<d}} y<x) h)

-- (ρ · B^m)^d ≤ (A^m)^d gives ρ · B^m ≤ A^m.
power-comparison : ∀ A B m d ρ → 0 < d → (ρ * B ^ m) ^ d ≤ (A ^ m) ^ d → ρ * B ^ m ≤ A ^ m
power-comparison A B m d ρ 0<d = pow-reflect d (ρ * B ^ m) (A ^ m) 0<d

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)

  -- Arithmetic.EnergyRankDecay.rank-loss-energy from a certificate and the integer
  -- power comparison (ρ q · B^(suc k))^d ≤ (A^(suc k))^d at every prime.
  rank-loss-certificate : 1 ≤ r → (c : RationalCertificate r) → (D h d : ℕ) → 0 < h → 0 < d →
    ∀ k → D * RationalCertificate.A c ≤ k → ∀ (sk : Result (power (suc k) X)) {qs}
    (e ρ : ℕ → ℕ) →
    (∀ q → (ρ q * RationalCertificate.B c ^ suc k) ^ d ≤ (RationalCertificate.A c ^ suc k) ^ d) →
    Primes qs → Unique qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
  rank-loss-certificate r≥1 (cert A B 0<A 0<B A<Br) D h d 0<h 0<d k Dk≤k sk e ρ bound =
    rank-loss-energy s r≥1 A B D h 0<A 0<B A<Br 0<h k Dk≤k sk e ρ
      (λ q → power-comparison A B (suc k) d (ρ q) 0<d (bound q))
