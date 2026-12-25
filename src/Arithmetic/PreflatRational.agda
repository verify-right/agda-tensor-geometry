{-# OPTIONS --safe --without-K #-}
-- ℚ satisfies the ring hypotheses of `Arithmetic.PreflatWorld` and `Arithmetic.PreflatEmbedding`:
-- a commutative semiring at level 0 with decidable equality, inverses of nonzero elements and 1 ≠ 0.
-- Equality is `_≡_`. The inverse is the standard library's `1/_`.
module Arithmetic.PreflatRational where

open import Algebra.Bundles using (CommutativeSemiring; CommutativeRing)
open import Data.Product.Base using (∃; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; 1/_; _*_; ≢-nonZero)
open import Data.Rational.Properties using (+-*-commutativeRing; _≟_; *-inverseʳ)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

ℚ-semiring : CommutativeSemiring _ _
ℚ-semiring = CommutativeRing.commutativeSemiring +-*-commutativeRing

ℚ-≟ = _≟_

ℚ-inv : ∀ {x : ℚ} → ¬ x ≡ 0ℚ → ∃ λ y → x * y ≡ 1ℚ
ℚ-inv {x} ne = let instance _ = ≢-nonZero ne in 1/ x , *-inverseʳ x

ℚ-1≉0 : ¬ 1ℚ ≡ 0ℚ
ℚ-1≉0 ()
