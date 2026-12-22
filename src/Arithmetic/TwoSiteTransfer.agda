{-# OPTIONS --safe --without-K #-}
-- The rational rank price of a two-site matrix, carried into the deficit
-- hypothesis of Arithmetic.RankLossBudget.
--
-- Let s be a Smith result for the integer matrix X, r its pivot count
-- (Arithmetic.SmithRankPrice.rank), and P a normalized price of arity 2 with
-- values in a commutative semiring. Arithmetic.SmithRankPrice.Price.Of.rank-price
-- gives price (ι X) ≈ r × 1#. Fix k, a Smith result sk for the (suc k)-fold
-- Kronecker power, and Pw ≈ (r ^ suc k) × 1#, the price of that power. The
-- price of a power is not derived here: Pw and its equation are hypotheses.
--
-- The ratio hypothesis is a cross-multiplied inequality of prices at every
-- listed prime q,
--
--   (ρ q · b) × 1#  ≤ᵥ  a × Pw,
--
-- where ρ q is the rank of the approximant at q. Reading it through
-- Pw ≈ (r ^ suc k) × 1# and a reflection of ≤ᵥ on natural-number multiples
-- gives ρ q · b ≤ a · r ^ suc k, the hypothesis of
-- Arithmetic.UniformRankRatio.rank-loss-uniform. Its conclusion is returned
-- with the approximants, the primes and their uniqueness unchanged.
--
-- Hypotheses on the comparison: it respects ≈ on the right, and reflects
-- natural-number multiples of 1#. For the order on ℕ with the usual semiring
-- both are immediate.
module Arithmetic.TwoSiteTransfer where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; _<_)
import Data.Nat.Base as N
open import Data.Integer.Base using (∣_∣)
open import Data.List.Relation.Unary.All using (All; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as NP
private
  Zring = ℤP.+-*-commutativeRing
open import Matrix.Base (CommutativeRing.semiring Zring) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Zring) using (power)
open import Matrix.Frobenius (CommutativeRing.commutativeSemiring Zring) using (energy)
import Matrix.Base (CommutativeRing.semiring Zring) as MZ
open import Integer.Smith using (Result)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.MinorPrimePower using (Approximant)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.SmithRankPrice using (QS; rank; module Price)
open import Arithmetic.SmithChangeOfScalars using (ιM)
import Arithmetic.TwoSiteNormalForm QS as NF
open import Arithmetic.UniformRankRatio using (rank-loss-uniform)

module Transfer {cv ℓv o} (Pr : CommutativeSemiring cv ℓv)
  (_≤ᵥ_ : CommutativeSemiring.Carrier Pr → CommutativeSemiring.Carrier Pr → Set o)
  where

  open CommutativeSemiring Pr
    using (Carrier; _≈_; _+_; 1#; refl; sym; trans; +-cong; +-identityˡ)
  open import Arithmetic.NormalizedPrice QS Pr _≤ᵥ_ using (Normalized)
  open import Algebra.Properties.Semiring.Mult (CommutativeSemiring.semiring Pr)
    using (_×_; ×-homo-+)

  -- m × (n × x) ≈ (m · n) × x.
  ×-assoc : ∀ m n x → m × (n × x) ≈ (m * n) × x
  ×-assoc zero n x = refl
  ×-assoc (suc m) n x =
    trans (+-cong refl (×-assoc m n x)) (sym (×-homo-+ x n (m * n)))

  -- The scaled price hypothesis, read at ℕ.
  ratio-from-prices : ∀ (resp : ∀ {x y z} → x ≤ᵥ y → y ≈ z → x ≤ᵥ z)
    (reflect : ∀ {m n} → (m × 1#) ≤ᵥ (n × 1#) → m ≤ n)
    ρb a R (Pw : Carrier) → Pw ≈ (R × 1#) →
    (ρb × 1#) ≤ᵥ (a × Pw) → ρb ≤ a * R
  ratio-from-prices resp reflect ρb a R Pw eq hyp =
    reflect (resp hyp (trans (×-cong a eq) (×-assoc a R 1#)))
    where
    ×-cong : ∀ a {x y} → x ≈ y → a × x ≈ a × y
    ×-cong zero eq = refl
    ×-cong (suc a) eq = +-cong eq (×-cong a eq)

  module Of {m n} {X : MZ.Matrix m n} (s : Result X) where
    open Certificate s using (r)

    -- Cross-multiplied price ratio ⟹ budget bound at the power suc k.
    two-site-transfer :
      (resp : ∀ {x y z} → x ≤ᵥ y → y ≈ z → x ≤ᵥ z) →
      (reflect : ∀ {m n} → (m × 1#) ≤ᵥ (n × 1#) → m ≤ n) →
      1 ≤ r → ∀ k (sk : Result (power (suc k) X)) {qs}
      (e ρ : ℕ → ℕ) (D h a b : ℕ) → 0 < b → D * a ≤ h * b →
      (Pw : Carrier) → Pw ≈ ((r ^ suc k) × 1#) →
      Primes qs → Unique qs →
      All (λ q → ((ρ q * b) × 1#) ≤ᵥ (a × Pw)) qs →
      All (λ q → Approximant sk q (e q) (ρ q)) qs →
      budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
    two-site-transfer resp reflect r≥1 k sk e ρ D h a b 0<b Da≤hb Pw eq ps us ratio approx =
      rank-loss-uniform s r≥1 k sk e ρ D h a b 0<b Da≤hb ps us
        (map (λ {q} hyp → ratio-from-prices resp reflect (ρ q * b) a (r ^ suc k) Pw eq hyp) ratio)
        approx

    -- First power, k = 0: Pw is the rational rank price itself, supplied by
    -- Arithmetic.SmithRankPrice.Price.Of.rank-price for a normalized price of
    -- arity 2 with antisymmetric comparison.
    module First (Pn : Normalized 2)
      (anti : ∀ {a b} → a ≤ᵥ b → b ≤ᵥ a → a ≈ b) where
      open Normalized Pn using (price)
      open Price Pr _≤ᵥ_ using ()
      module RP = Price.Of Pr _≤ᵥ_ s Pn anti

      two-site-transfer-first :
        (resp : ∀ {x y z} → x ≤ᵥ y → y ≈ z → x ≤ᵥ z) →
        (reflect : ∀ {m n} → (m × 1#) ≤ᵥ (n × 1#) → m ≤ n) →
        1 ≤ r → ∀ (sk : Result (power 1 X)) {qs}
        (e ρ : ℕ → ℕ) (D h a b : ℕ) → 0 < b → D * a ≤ h * b →
        Primes qs → Unique qs →
        All (λ q → ((ρ q * b) × 1#) ≤ᵥ (a × price (NF.asTensor (ιM X)))) qs →
        All (λ q → Approximant sk q (e q) (ρ q)) qs →
        budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * 1)
      two-site-transfer-first resp reflect r≥1 sk e ρ D h a b 0<b Da≤hb ps us ratio approx =
        two-site-transfer resp reflect r≥1 0 sk e ρ D h a b 0<b Da≤hb
          (price (NF.asTensor (ιM X)))
          (PE.subst (λ z → price (NF.asTensor (ιM X)) ≈ (z × 1#))
            (PE.sym (NP.*-identityʳ r)) RP.rank-price)
          ps us ratio approx
