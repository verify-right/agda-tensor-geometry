{-# OPTIONS --safe --without-K #-}
-- Divisibility and magnitude transport from an even radix to its
-- factor of two.
--
-- Write D = 2k for an even radix D ≥ 2 (k ≥ 1) and n for the number of
-- places expressed in that radix. If Dⁿ divides an integer z, then 2ʰ
-- divides z for every h ≤ n: Dⁿ = 2ⁿ·kⁿ is a multiple of 2ⁿ, and a
-- smaller power of 2 divides a larger one. The same hypothesis D ≥ 2
-- gives the parallel magnitude fact 2ʰ ≤ Dⁿ, needed when an error bound
-- is stated as "denominator at most Dⁿ" and must be compared against a
-- base-2 denominator 2ʰ: 2ʰ ≤ 2ⁿ because h ≤ n, and 2ⁿ ≤ Dⁿ because
-- 2 ≤ D.
--
-- Both facts only transport an existing bound along the factorisation
-- Dⁿ = 2ⁿ·kⁿ; neither says anything about how a radix-D rounding map
-- relates to a radix-2 one (no local map is rounded here).
--
-- Source: `Matrix.DivisibilityBudget` for ring divisibility
-- (`∣-trans`, `^-∣`), reused unchanged from the pinned revision used
-- elsewhere in this queue:
-- https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/DivisibilityBudget.agda
-- and the ring fact `∣-mulʳ` ("a divisor of a factor divides any
-- multiple of that factor") reused from `Arithmetic.MinorExponent`,
-- already integrated in this library. Context (not a port of a
-- numbered theorem, only supporting arithmetic): "Arithmetic tensor
-- geometry",
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.EvenRadixError where

open import Data.Integer.Base using (ℤ; +_; _*_)
open import Data.Integer.Properties
  using (+-*-commutativeRing; *-identityˡ)
open import Data.Nat.Base as ℕ using (ℕ; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; subst)

open import Algebra.Bundles using (CommutativeRing)
open import Matrix.DivisibilityBudget +-*-commutativeRing public
  using (_∣_; ∣-trans; ^-∣; _^_)
open import Arithmetic.MinorExponent using (∣-mulʳ)
open import Algebra.Properties.CommutativeSemiring.Exp
  (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (^-distrib-*)

-- The radix-two unit, as an integer.

two : ℤ
two = + 2

------------------------------------------------------------------------
-- Divisibility: 2ʰ ∣ Dⁿ ∣ z gives 2ʰ ∣ z.

-- Any element divides itself: the reflexive case of `_∣_`, seeding
-- `∣-mulʳ` below.
∣-refl : ∀ (d : ℤ) → d ∣ d
∣-refl d = + 1 , sym (*-identityˡ d)

-- 2ⁿ divides Dⁿ = (2k)ⁿ, since (2k)ⁿ = 2ⁿ·kⁿ is a multiple of 2ⁿ.
pow-two-∣-pow-even-radix : ∀ k n → two ^ n ∣ (two * (+ k)) ^ n
pow-two-∣-pow-even-radix k n =
  subst (two ^ n ∣_) (sym (^-distrib-* two (+ k) n))
        (∣-mulʳ ((+ k) ^ n) (∣-refl (two ^ n)))

-- If Dⁿ divides an integer z, so does 2ʰ for every h ≤ n.
even-radix-error-∣ : ∀ k n h (z : ℤ) → h ≤ n →
  (two * (+ k)) ^ n ∣ z → two ^ h ∣ z
even-radix-error-∣ k n h z h≤n Dⁿ∣z =
  ∣-trans (^-∣ two h≤n) (∣-trans (pow-two-∣-pow-even-radix k n) Dⁿ∣z)

------------------------------------------------------------------------
-- Magnitude: the same bound for the low-error denominator, 2ʰ ≤ Dⁿ.

even-radix-error-≤ : ∀ k n h → 1 ≤ k → h ≤ n →
  2 ℕ.^ h ℕ.≤ (2 ℕ.* k) ℕ.^ n
even-radix-error-≤ k n h 1≤k h≤n =
  ℕP.≤-trans (ℕP.^-monoʳ-≤ 2 h≤n) (ℕP.^-monoˡ-≤ n two≤2k)
  where
  two≤2k : 2 ℕ.≤ 2 ℕ.* k
  two≤2k = subst (ℕ._≤ 2 ℕ.* k) (ℕP.*-identityʳ 2) (ℕP.*-monoʳ-≤ 2 1≤k)
