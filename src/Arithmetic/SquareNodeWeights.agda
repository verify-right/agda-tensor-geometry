{-# OPTIONS --safe --without-K #-}
-- Node data for the Vandermonde filter of Eto, Theorem 7.8 ("The values of T_C"), in
-- T. Eto, *The Integers We Thought We Knew*, v1, §7.3, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- `Arithmetic.SquareFilterPair.Pair.Both` is parametrised by an abstract unit-separated node list `as`, a separation
-- witness `sep : Sep as`, and a centre index `centre` with `toℕ centre ≡ 2 * n`; it then extracts, by
-- `Arithmetic.SquareFilterExponent.Filter.At.survives`/`vanishes`, the coefficient at Vandermonde row `2 * n` of the
-- unique interpolant through those nodes. This module supplies the concrete instance Eto actually uses: L = 4n + 1
-- rational nodes 1, 2, …, 4n + 1 (q = n + 1, so the filter degree 4n lies strictly below L), taken from
-- `Arithmetic.RationalBini.nodes` (unit-separated by `Arithmetic.RationalBini.separated`), with the centre row set to
-- the index holding the value 2n + 1, i.e. list position 2n counted from the front.
module Arithmetic.SquareNodeWeights where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; length)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Rational.Base using (ℚ)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Arithmetic.RationalBini using (nodes; size; separated)

private
  R : CommutativeRing _ _
  R = Q.+-*-commutativeRing

open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.SquareFilterPair using (module Pair)
open import Arithmetic.SquareFilterExponent using (square-exponent; square-exponent-identity)
open CommutativeRing R using (_≈_; 1#)

------------------------------------------------------------------------
-- L = 4n + 1 rational nodes 1, …, 4n + 1.

L : ℕ → ℕ
L n = 4 * n + 1

square-nodes : ℕ → List ℚ
square-nodes n = nodes (L n)

square-nodes-length : ∀ n → length (square-nodes n) ≡ L n
square-nodes-length n = size (L n)

square-sep : ∀ n → Sep (square-nodes n)
square-sep n = separated (L n)

-- 2n and 4n both lie strictly inside the L = 4n + 1 node list: 4n + 1 = 2n + (2n + 1) = 4n + 1.
private
  double : ∀ n → 2 * n + 2 * n ≡ 4 * n
  double = solve-∀

  plus-one : ∀ n → suc (4 * n) ≡ 4 * n + 1
  plus-one = solve-∀

square-centre-bound : ∀ n → 2 * n < L n
square-centre-bound n =
  NP.≤-trans (s≤s (NP.≤-trans (NP.m≤m+n (2 * n) (2 * n)) (NP.≤-reflexive (double n)))) (NP.≤-reflexive (plus-one n))

square-centre-in-range : ∀ n → 2 * n < length (square-nodes n)
square-centre-in-range n = NP.≤-trans (square-centre-bound n) (NP.≤-reflexive (sym (square-nodes-length n)))

square-centre : ∀ n → Fin (length (square-nodes n))
square-centre n = fromℕ< (square-centre-in-range n)

square-centre≡ : ∀ n → toℕ (square-centre n) ≡ 2 * n
square-centre≡ n = FP.toℕ-fromℕ< (square-centre-in-range n)

-- 4n lies strictly below the node count L = 4n + 1.
square-nodes-bound : ∀ n → 4 * n < length (square-nodes n)
square-nodes-bound n =
  NP.≤-trans (NP.≤-trans (NP.n<1+n (4 * n)) (NP.≤-reflexive (plus-one n))) (NP.≤-reflexive (sym (square-nodes-length n)))

------------------------------------------------------------------------
-- The instance of `SquareFilterPair.Pair.Both` on these nodes.

module Instance (n : ℕ) = Pair.Both R (square-nodes n) (square-sep n) n
  (square-centre n) (square-centre≡ n) (square-nodes-bound n)

------------------------------------------------------------------------
-- n = 0: L = 1 node (the single rational 1), centre = the only index, and every label is forced to 0.
-- `paired` then reduces to the product of two trivially-surviving filtered sums, so it is 1#, and the joint
-- ε-exponent `square-exponent` collapses to the constant 0 = 6 · 0 · 0 (the base case of Theorem 7.8's cutoff
-- `Arithmetic.SquareFilterExponent.cutoff-bound`).

paired-zero : Instance.paired 0 0 0 0 0 0 0 0 0 ≈ 1#
paired-zero = Instance.paired-survives 0 z≤n z≤n z≤n z≤n refl z≤n z≤n z≤n z≤n refl

square-exponent-zero : square-exponent 0 0 0 0 0 0 0 0 0 ≡ 0
square-exponent-zero = square-exponent-identity 0 0 0 0 0 0 0 0 0 z≤n z≤n refl refl
