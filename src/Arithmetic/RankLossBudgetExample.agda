{-# OPTIONS --safe --without-K #-}
-- Executable checks of Arithmetic.RankLossBudget.rank-loss-budget.
--
-- X = diag(4, 9), as in Arithmetic.MinorPrimePowerExample, has rational
-- rank 2 and Smith index d = 36. Taking k = 0 so that power (suc k) X
-- reduces to X itself (power 1 X = X ⊗ [1] ≡ X after unfolding ⊗ against
-- the 1×1 matrix of ones), the two local rank-1 approximants B₂ ≡ X
-- (mod 4) and B₃ ≡ X (mod 9) give the two-prime instance of
-- rank-loss-budget; a second instance takes D = h, the singular,
-- zero-deficit case where the shortfall exponent (D ∸ h) vanishes and
-- both sides collapse to 1.
module Arithmetic.RankLossBudgetExample where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; z≤n; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using ([]; _∷_)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Integer.Base using (+_; ∣_∣)
open import Data.Integer.Divisibility.Signed using (divides)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Z.+-*-commutativeRing) using (power)
open import Matrix.Frobenius (CommutativeRing.commutativeSemiring Z.+-*-commutativeRing) using (energy)
open import Integer.Smith using (smith)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank; smith-rank)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.MinorPrimePower using (Approximant; approximant)
open import Arithmetic.RankLossBudget using (rank-loss-budget)
open import Arithmetic.PrimeBudget using (budget)

private
  X B₂ B₃ : Matrix 2 2
  X zero zero = + 4
  X (suc zero) (suc zero) = + 9
  X _ _ = + 0
  B₂ (suc zero) (suc zero) = + 9
  B₂ _ _ = + 0
  B₃ zero zero = + 4
  B₃ _ _ = + 0

  rank₂ : Rank (λ i j → ι (B₂ i j)) 1
  rank₂ = smith-rank (smith B₂)

  rank₃ : Rank (λ i j → ι (B₃ i j)) 1
  rank₃ = smith-rank (smith B₃)

  -- power 1 X computes (definitionally, via ⊗ with the 1×1 matrix of
  -- ones and 2 ^ 1 ≡ 2) to the same entries as X, so the same local
  -- congruences and ranks witness Approximant for sk = smith (power 1 X).
  sk = smith (power 1 X)

  approximant₂ : Approximant sk 0 2 1
  approximant₂ = approximant B₂ rank₂ λ where
    zero zero → divides (+ 1) refl
    zero (suc zero) → divides (+ 0) refl
    (suc zero) zero → divides (+ 0) refl
    (suc zero) (suc zero) → divides (+ 0) refl

  approximant₃ : Approximant sk 1 1 1
  approximant₃ = approximant B₃ rank₃ λ where
    zero zero → divides (+ 0) refl
    zero (suc zero) → divides (+ 0) refl
    (suc zero) zero → divides (+ 0) refl
    (suc zero) (suc zero) → divides (+ 3) refl

qs : List ℕ
qs = 0 ∷ 1 ∷ []

e ρ : ℕ → ℕ
e 0 = 2
e 1 = 1
e _ = 0
ρ 0 = 1
ρ 1 = 1
ρ _ = 0

-- The two-prime deficit hypothesis D * ρ q ≤ h * r ^ 1 at both listed
-- primes, with D = 2 (= r), h = 1: 2*1 = 2 ≤ 1*2 = 2, at both q = 0, 1.
nontrivial-two-prime : All (λ q → 2 * ρ q ≤ 1 * Certificate.r (smith X) ^ 1) qs
nontrivial-two-prime = s≤s (s≤s z≤n) ∷ s≤s (s≤s z≤n) ∷ []

nontrivial : budget e qs ^ (2 * (2 ∸ 1)) ≤
             ∣ energy X ∣ ^ (2 * suc zero)
nontrivial = rank-loss-budget (smith X) (s≤s z≤n) zero sk e ρ 2 1
  (from-yes (prime? 2) ∷ from-yes (prime? 3) ∷ [])
  (((λ ()) ∷ []) ∷ [] ∷ [])
  nontrivial-two-prime
  (approximant₂ ∷ approximant₃ ∷ [])

-- The singular, zero-shortfall instance D = h = 1: the shortfall exponent
-- D ∸ h vanishes, so the left side collapses to budget e qs ^ 0 = 1,
-- independently of the per-prime deficit ρ.
singular-two-prime : All (λ q → 1 * ρ q ≤ 1 * Certificate.r (smith X) ^ 1) qs
singular-two-prime = s≤s z≤n ∷ s≤s z≤n ∷ []

singular : budget e qs ^ (2 * (1 ∸ 1)) ≤
           ∣ energy X ∣ ^ (1 * suc zero)
singular = rank-loss-budget (smith X) (s≤s z≤n) zero sk e ρ 1 1
  (from-yes (prime? 2) ∷ from-yes (prime? 3) ∷ [])
  (((λ ()) ∷ []) ∷ [] ∷ [])
  singular-two-prime
  (approximant₂ ∷ approximant₃ ∷ [])

_ : budget e qs ^ (2 * (1 ∸ 1)) ≡ 1
_ = refl
