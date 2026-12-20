{-# OPTIONS --safe --without-K #-}
-- Padding the signed binomial multiplier sum to a common range.
--
-- Clearing L poles multiplies a coefficient sequence by (1 - X)^L, whose
-- coefficients are the multipliers (-1)^a C(L, a). Since C(L, a) = 0 for
-- a > L, for every L ≤ H and every f : ℕ → ℤ (`padding`)
--
--   Σ_{a ≤ H} (-1)^a C(L, a) f a = Σ_{a ≤ L} (-1)^a C(L, a) f a.
--
-- Both sides are `Matrix.Base.sum` over ℤ, indexed by Fin (H + 1) and
-- Fin (L + 1). They are first rewritten as sums over natural indices
-- (`Finite.BoundedSumFin.sumN-fin`); the terms with L < a ≤ H vanish by
-- `Probability.FixedWeight.choose-above`, so `Polynomial.BoundedSum.sumN-ext`
-- drops them. A common H lets the channels for different clearing exponents
-- L share one multiplier index Fin (H + 1).
--
-- Source: constructive counterpart of the range-padding step of
-- `iterate_kernelDifference_eq_fin_sum` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickMultiplier.lean
-- where `multiplier L a` is alt a * C(L, a) and the step is
-- `Finset.sum_subset_zero_on_sdiff`. The finite-difference expansion
-- `iterate_kernelDifference_eq_sum` is not formalized here.
module Arithmetic.FermionPadding where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_)
open import Data.Fin.Base using (toℕ)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; trans; cong)
open import Probability.FixedWeight using (choose; choose-above)
open import Probability.FactorialInversion using (alt)
open import Matrix.Base ℤP.+-*-semiring using (sum)
open import Polynomial.BoundedSum ℤP.+-*-commutativeRing using (sumN; sumN-ext)
open import Finite.BoundedSumFin ℤP.+-*-commutativeRing using (sumN-fin)

-- The a-th term (-1)^a C(L, a) f a of the cleared sum.
term : ℕ → (ℕ → ℤ) → ℕ → ℤ
term L f a = alt a * + choose L a * f a

-- Terms above L vanish.
term-above : ∀ L f a → L ℕ.< a → term L f a ≡ + 0
term-above L f a L<a = trans (cong (λ c → alt a * + c * f a) (choose-above L a L<a))
  (trans (cong (_* f a) (ℤP.*-zeroʳ (alt a))) (ℤP.*-zeroˡ (f a)))

padding : ∀ {L H} (f : ℕ → ℤ) → L ≤ H →
  sum {suc H} (λ a → term L f (toℕ a)) ≡ sum {suc L} (λ a → term L f (toℕ a))
padding {L} {H} f L≤H = trans (sym (sumN-fin (suc H) (term L f)))
  (trans (sumN-ext (suc L) (suc H) (term L f) (ℕ.s≤s L≤H) (λ a L<a _ → term-above L f a L<a))
         (sumN-fin (suc L) (term L f)))
