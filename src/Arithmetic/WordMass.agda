{-# OPTIONS --safe --without-K #-}
-- Weighted sums over binary words, evaluated as the binomial expansion of (x+y)^n.
--
-- A word w : State n carries a mass: the product over its letters of x at every
-- true letter and y at every false letter (`mass`). Grouping these masses by
-- degree (`Arithmetic.BinomialGrouping.sumDegree`) collapses each group to a single
-- binomial summand, because every word of degree k has the same mass x^k * y^(n-k)
-- (`mass-eq`, from `Arithmetic.FermionBasis.weight`), and a constant summed over the
-- C(n,k) words of degree k is C(n,k) copies of it (`degree-term`).
--
-- Result.
--   `degree-term`  Σ_{|w| = k} mass(w) ≈ (n C k) × (x^k * y^(n-k)), the k-th term of the
--                  binomial expansion of x and y, for every k = toℕ i, i : Fin (suc n).
--
-- Summing `degree-term` over i, via `Arithmetic.BinomialGrouping.binomial-grouping`,
-- gives Σ_w mass(w) ≈ binomialExpansion n, so the Binomial Theorem for commutative
-- semirings (`Algebra.Properties.CommutativeSemiring.Binomial.theorem`, standard
-- library) computes the weighted sum over all 2^n words as (x+y)^n. This module
-- proves the grouping step (`degree-term`); it reuses, rather than reproves, the
-- Binomial Theorem itself.
--
-- Assumptions. R is a commutative semiring; no subtraction, division or decidable
-- equality in R is used.
--
-- Source. Grouping (x+y)^n by degree is the binomial expansion, standard since
-- Pascal; here it is derived from grouping binary words by degree (E. Eto, "The
-- integers we thought we knew: Arithmetic tensor geometry through the proofs of
-- Alpöge and OpenAI", arXiv:2612.04265v1, §4.3, https://arxiv.org/abs/2612.04265v1,
-- Theorem 3.5). Elementary formalization of the counting step, not a port of a
-- formal source; the summation identity itself is
-- `Algebra.Properties.CommutativeSemiring.Binomial.theorem` in the Agda standard
-- library (freely adapted from PR #1287 by Maciej Piechotka).
open import Algebra.Bundles using (CommutativeSemiring)

module Arithmetic.WordMass {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; z≤n; s≤s)
open import Data.Nat.Properties using (m≤n⇒m≤1+n; ∸-suc)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid

open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-congʳ; y*x^m*y^n≈x^m*y^[n+1])
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-congˡ)
import Algebra.Properties.Monoid.Sum +-monoid as Sum
open import Algebra.Properties.CommutativeSemiring.Binomial R using (binomialTerm)

open import Tensor.Finite R using (sum; sum-cong-≋)
open import Arithmetic.FermionBasis using (State; degree; choose; choose≡C; decode; weight)
open import Arithmetic.BinomialGrouping R using (sumDegree; fixed-degree-sum)

------------------------------------------------------------------------
-- The mass of a word

module _ (x y : Carrier) where

  -- The weighted mass of a word: multiply in x at every true letter, y at every
  -- false letter, in order.
  mass : ∀ {n} → State n → Carrier
  mass []          = 1#
  mass (true  ∷ w) = x * mass w
  mass (false ∷ w) = y * mass w

  private
    degree≤ : ∀ {n} (w : State n) → degree w ℕ.≤ n
    degree≤ []          = z≤n
    degree≤ (false ∷ w) = m≤n⇒m≤1+n (degree≤ w)
    degree≤ (true  ∷ w) = s≤s (degree≤ w)

  -- The mass of a word depends only on its length and degree: x to the degree,
  -- y to the complementary count of letters.
  mass-eq : ∀ {n} (w : State n) → mass w ≈ x ^ degree w * y ^ (n ∸ degree w)
  mass-eq []          = sym (*-identityˡ 1#)
  mass-eq (true  ∷ w) = trans (*-congˡ (mass-eq w)) (sym (*-assoc x _ _))
  mass-eq (_∷_ {n = n′} false w) =
    trans (*-congˡ (mass-eq w))
          (trans (y*x^m*y^n≈x^m*y^[n+1] (*-comm x y) (degree w) (n′ ∸ degree w))
                 (*-congˡ (^-congʳ y (P.sym (∸-suc (degree≤ w))))))

  ------------------------------------------------------------------------
  -- Grouping by degree identifies the binomial summands

  -- The degree-k group of word masses is the k-th binomial term: all C(n,k) words
  -- of degree k carry the same mass x^k * y^(n-k) (`mass-eq`, `weight`), so their
  -- sum is C(n,k) copies of it.
  degree-term : ∀ {n} (i : Fin (suc n)) → sumDegree (toℕ i) (mass {n}) ≈ binomialTerm x y n i
  degree-term {n} i = begin
    sumDegree k (mass {n})
      ≈⟨ fixed-degree-sum k (mass {n}) ⟩
    sum {choose n k} (λ j → mass (decode {n} {k} j))
      ≈⟨ sum-cong-≋ (λ j → trans (mass-eq (decode {n} {k} j))
                                  (reflexive (P.cong (λ d → x ^ d * y ^ (n ∸ d)) (weight {n} {k} j)))) ⟩
    sum {choose n k} (λ _ → x ^ k * y ^ (n ∸ k))
      ≈⟨ Sum.sum-replicate (choose n k) ⟩
    choose n k × (x ^ k * y ^ (n ∸ k))
      ≈⟨ ×-congˡ (choose≡C n k) ⟩
    binomialTerm x y n i
      ∎
    where
    k = toℕ i
