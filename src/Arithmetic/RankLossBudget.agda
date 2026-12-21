{-# OPTIONS --safe --without-K #-}
-- Rank-free, prime-free form of Eto, Proposition 5.5, squared and reflected.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
--
-- Arithmetic.BudgetDeficit.budget-deficit gives
--   B ^ ((D ∸ h) * R) ≤ b ^ D
-- where B = budget e qs and b = budget (λ q → e q * (R ∸ ρ q)) qs.
-- Arithmetic.EnergyPowerBudget.energy-power-budget gives, for the same b
-- and R = r ^ suc k with r ≥ 1,
--   b * b ≤ E ^ (suc k * R)
-- where E = ∣ energy X ∣.
--
-- Squaring the first inequality and raising the second to the D-th power
-- both produce (b * b) ^ D as a common middle term, giving
--   B ^ (2 * (D ∸ h) * R) ≤ E ^ (D * suc k * R).
-- Since R = r ^ suc k ≥ 1 is a common positive factor of both exponents, it
-- may be cancelled (Section "Reflecting a common exponent factor" below),
-- leaving the rank-free, R-free bound
--   B ^ (2 * (D ∸ h)) ≤ E ^ (D * suc k).
module Arithmetic.RankLossBudget where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; _<_; >-nonZero; NonZero)
import Data.Nat.Properties as N
open import Data.Integer.Base using (∣_∣)
import Data.Integer.Properties as Z
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; trans; cong; subst; subst₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
private
  Zring = Z.+-*-commutativeRing
  Zsemi = CommutativeRing.commutativeSemiring Zring
open import Matrix.Base (CommutativeRing.semiring Zring) using (Matrix)
open import Matrix.Kronecker Zsemi using (power)
open import Matrix.Frobenius Zsemi using (energy)
open import Integer.Smith using (Result)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.MinorPrimePower using (Approximant)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.BudgetDeficit using (budget-deficit)
open import Arithmetic.EnergyPowerBudget using (energy-power-budget)

-- Reflecting a common exponent factor.
--
-- If m ^ (n * t) ≤ l ^ (p * t) for some t > 0, then m ^ n ≤ l ^ p: raising
-- both sides of m ^ n ≤ l ^ p (or its negation) to the t-th power preserves
-- (or, since _^ t is strictly order-reflecting for t > 0, falsifies) the
-- comparison, so the hypothesis forces m ^ n ≤ l ^ p directly.
private
  pow-cancel-factor : ∀ m n l p t → .{{NonZero t}} →
    m ^ (n * t) ≤ l ^ (p * t) → m ^ n ≤ l ^ p
  pow-cancel-factor m n l p t hyp with N.<-cmp (m ^ n) (l ^ p)
  ... | tri< lt _ _  = N.<⇒≤ lt
  ... | tri≈ _ eq _  = N.≤-reflexive eq
  ... | tri> _ _ gt  = ⊥-elim (N.<⇒≱
      (subst₂ _<_ (N.^-*-assoc l p t) (N.^-*-assoc m n t) (N.^-monoˡ-< t gt))
      hyp)

  -- a * (b * c) ≡ (a * c) * b, the rearrangement BudgetDeficit calls
  -- `rearrange`, used here to move the common factor R to the right.
  swap : ∀ a b c → a * (b * c) ≡ (a * c) * b
  swap a b c = trans (cong (a *_) (N.*-comm b c)) (sym (N.*-assoc a c b))

  -- b ^ 2 ≡ b * b, the η-free unfolding of squaring.
  pow2-eq : ∀ b → b ^ 2 ≡ b * b
  pow2-eq b = cong (b *_) (N.*-identityʳ b)

-- Eto, Proposition 5.5, squared and reflected: combining the squared budget
-- deficit with the squared energy budget, then cancelling the common factor
-- R = r ^ suc k from both exponents.
module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)

  rank-loss-budget : 1 ≤ r → ∀ k (sk : Result (power (suc k) X)) {qs}
    (e ρ : ℕ → ℕ) (D h : ℕ) → Primes qs → Unique qs →
    All (λ q → D * ρ q ≤ h * r ^ suc k) qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
  rank-loss-budget r≥1 k sk {qs} e ρ D h ps us deficit approx =
    pow-cancel-factor (budget e qs) (2 * (D ∸ h)) ∣ energy X ∣ (D * suc k) R
      {{N.m^n≢0 r (suc k) {{>-nonZero r≥1}}}}
      (N.≤-trans step1 step2)
    where
    R = r ^ suc k
    b = budget (λ q → e q * (R ∸ ρ q)) qs

    -- (D ∸ h) * R * 2 ≡ 2 * (D ∸ h) * R
    lemma-L : (D ∸ h) * R * 2 ≡ 2 * (D ∸ h) * R
    lemma-L = trans (N.*-assoc (D ∸ h) R 2)
      (trans (swap (D ∸ h) R 2) (cong (_* R) (N.*-comm (D ∸ h) 2)))

    -- suc k * R * D ≡ D * suc k * R
    lemma-R : suc k * R * D ≡ D * suc k * R
    lemma-R = trans (N.*-assoc (suc k) R D)
      (trans (swap (suc k) R D) (cong (_* R) (N.*-comm (suc k) D)))

    -- Squaring BudgetDeficit.budget-deficit:
    --   B ^ ((D ∸ h) * R) ≤ b ^ D   ⟹   B ^ (2 * (D ∸ h) * R) ≤ (b * b) ^ D
    step1 : budget e qs ^ (2 * (D ∸ h) * R) ≤ (b * b) ^ D
    step1 = subst₂ _≤_
      (trans (N.^-*-assoc (budget e qs) ((D ∸ h) * R) 2) (cong (budget e qs ^_) lemma-L))
      (trans (N.^-*-assoc b D 2)
        (trans (cong (b ^_) (N.*-comm D 2))
          (trans (sym (N.^-*-assoc b 2 D)) (cong (_^ D) (pow2-eq b)))))
      (N.^-monoˡ-≤ 2 (budget-deficit e ρ D h R deficit))

    -- Raising EnergyPowerBudget.energy-power-budget to the D-th power:
    --   b * b ≤ E ^ (suc k * R)   ⟹   (b * b) ^ D ≤ E ^ (D * suc k * R)
    step2 : (b * b) ^ D ≤ ∣ energy X ∣ ^ (D * suc k * R)
    step2 = subst (λ z → (b * b) ^ D ≤ z)
      (trans (N.^-*-assoc ∣ energy X ∣ (suc k * R) D) (cong (∣ energy X ∣ ^_) lemma-R))
      (N.^-monoˡ-≤ D (energy-power-budget s r≥1 k sk e ρ ps us approx))
