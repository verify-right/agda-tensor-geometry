{-# OPTIONS --safe --without-K #-}
-- The fractional part of a nonnegative integer multiple lies in [0, 1).
--
-- For n : ℕ and p : ℚ with 0ℚ ≤ p, write q = natℚ n * p. Then
--     0ℚ ≤ q − ι ⌊q⌋ < 1ℚ.
-- natℚ is `Arithmetic.NatRational.natℚ`, ⌊_⌋ is
-- `Data.Rational.Base.floor` and ι : ℤ → ℚ is
-- `Arithmetic.IntegerRational.ι`. The product q is nonnegative: natℚ n
-- is, by `nat-nonneg`, and left multiplication by a nonnegative
-- rational preserves ≤ (`Data.Rational.Properties.*-monoˡ-≤-nonNeg`),
-- using natℚ n * 0ℚ ≡ 0ℚ. The two bounds are
-- `FloorRemainder.rem-nonneg` and `rem-lt1` at this one rational q.
-- Both statements keep the hypothesis 0ℚ ≤ p.
--
-- The fractional-part bounds themselves are those of
-- `Arithmetic.FloorRemainder`.
module Arithmetic.FloorScale where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; _-_; _≤_; _<_; floor; nonNegative)
open import Data.Rational.Properties
  using (≤-trans; ≤-reflexive; *-monoˡ-≤-nonNeg; *-zeroʳ)
open import Relation.Binary.PropositionalEquality using (sym)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.NatRational using (natℚ; nat-nonneg)
open import Arithmetic.FloorRemainder using (rem-nonneg; rem-lt1)

private
  -- 0ℚ ≤ natℚ n * p. Left multiplication by natℚ n sends 0ℚ ≤ p to
  -- natℚ n * 0ℚ ≤ natℚ n * p, and the left-hand side is 0ℚ.
  nat*p-nonneg : ∀ n p → 0ℚ ≤ p → 0ℚ ≤ natℚ n * p
  nat*p-nonneg n p 0≤p =
    ≤-trans
      (≤-reflexive (sym (*-zeroʳ (natℚ n))))
      (*-monoˡ-≤-nonNeg (natℚ n) {{nonNegative (nat-nonneg n)}} 0≤p)

-- 0ℚ ≤ (natℚ n * p) − ι ⌊natℚ n * p⌋.
scale-rem-nonneg : ∀ n p → 0ℚ ≤ p →
  0ℚ ≤ natℚ n * p - ι (floor (natℚ n * p))
scale-rem-nonneg n p 0≤p = rem-nonneg (natℚ n * p) (nat*p-nonneg n p 0≤p)

-- (natℚ n * p) − ι ⌊natℚ n * p⌋ < 1ℚ.
scale-rem-lt1 : ∀ n p → 0ℚ ≤ p →
  natℚ n * p - ι (floor (natℚ n * p)) < 1ℚ
scale-rem-lt1 n p 0≤p = rem-lt1 (natℚ n * p) (nat*p-nonneg n p 0≤p)
